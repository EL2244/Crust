//! Signing on an ideal preprocessing: a stock key split into three uniform pieces mod q, nonces and commitments
//! drawn as the specification's section 3 says, and the dealer's tags from tags.rs. The tests check byte for byte
//! that an attempt is a pass of FIPS 204's loop, measure the pass rates, and show that each cheating move on the tags
//! and each damaged message is refused.
//!
//! Signer e is E1 for 0 and E2 for 1. Its own piece is e (A or B), piece 2 is C, and the keys that check its tags
//! belong to the other signer, v = 1 - e.
use harness::stock::assert_verifies;
use mldsa::hash::commitment_hash;
use mldsa::ring::{add, centre, from_signed, mul, multiply, sub};
use mldsa::round::{differences, high_bits, low_bits, weight};
use mldsa::sample::challenge;
use mldsa::{MAX_K, MAX_L, Poly, PublicKey, Set, Stream, Xof};
use nunatak::Abort;
use nunatak::draw;
use nunatak::field::{Field, Gf256};
use nunatak::hash::{Key, Sid};
use nunatak::online::{self, Answered, BatchHeld, Held, KeyHeld, Started, Step3};
use nunatak::params::{
    COMMIT_LEN, G, MASK_LOW, MASK_VALUES, MASK2_LOW, MASK2_VALUES, NONCE_LEN, Q, T1_LOW, T3_LOW,
};
use nunatak::tags::{self, Chi, Tag};

const SET: Set = Set::MlDsa65;
const CTX: &[u8] = b"nunatak";

fn stream(label: &str, a: u64, b: u64) -> Stream {
    Xof::labelled(b"nunatak/test-online")
        .with(label.as_bytes())
        .with(&a.to_le_bytes())
        .with(&b.to_le_bytes())
        .finish()
}

fn uniform(label: &str, a: u64, b: u64, n: usize) -> Vec<u32> {
    let mut v = vec![0; n];
    draw::uniform(&mut stream(label, a, b), &mut v);
    v
}

fn flat(polys: &[Poly], n: usize) -> Vec<u32> {
    polys[..n].iter().flat_map(|p| p.iter().copied()).collect()
}

fn polys(v: &[u32]) -> [Poly; MAX_K] {
    let mut out = [[0; 256]; MAX_K];
    for i in 0..v.len() {
        out[i / 256][i % 256] = v[i];
    }
    out
}

/// c s mod q, polynomial by polynomial.
fn times_c(c: &Poly, s: &[u32]) -> Vec<u32> {
    let p = polys(s);
    (0..s.len() / 256).flat_map(|r| multiply(c, &p[r])).collect()
}

/// A v mod q for a vector v of 1280 values.
fn times_a(pk: &PublicKey, v: &[u32]) -> Vec<u32> {
    let mut out = [[0; 256]; MAX_K];
    pk.a.times(&polys(v)[..MAX_L], &mut out);
    flat(&out, 6)
}

/// The key, its pieces A, B and C, and the dealer's copies of the two keys that check tags.
struct World {
    seed: u64,
    pk_bytes: Vec<u8>,
    pk: PublicKey,
    s1: Vec<u32>,
    t0: Vec<u32>,
    s2: Vec<u32>,
    s1_pieces: [Vec<u32>; 3],
    s2_pieces: [Vec<u32>; 3],
    chi: [Chi; 2],
}

fn sid(seed: u64) -> Sid {
    let mut s = [0; 64];
    stream("sid", seed, 0).squeeze(&mut s);
    s
}

fn mac_key(seed: u64) -> Key {
    let mut k = [0; 32];
    stream("mac key", seed, 0).squeeze(&mut k);
    k
}

/// The key of signer v that checks the other signer's key tags.
fn chi_of(seed: u64, v: usize) -> Chi {
    Chi::draw(&mut stream("chi", seed, v as u64))
}

fn key_masks_of(seed: u64, v: usize) -> Vec<Tag> {
    let mut s = stream("key masks", seed, v as u64);
    (0..tags::KEY_TAGS).map(|_| tags::draw_mask(&mut s)).collect()
}

/// K and K' of attempt t that signer v uses to check the other signer's nonce and commitment.
fn tag_masks(seed: u64, t: u32, v: usize) -> (Tag, Tag) {
    let mut s = stream("tag masks", seed, 2 * t as u64 + v as u64);
    (tags::draw_mask(&mut s), tags::draw_mask(&mut s))
}

/// (Delta, beta) of attempt t that signer v uses to check the other signer's eta.
fn eta_key(seed: u64, t: u32, v: usize) -> (Gf256, Gf256) {
    let mut s = stream("eta key", seed, 2 * t as u64 + v as u64);
    (Gf256::draw(&mut s), Gf256::draw(&mut s))
}

fn world(seed: u64) -> World {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    let mut key_seed = [0; 32];
    stream("key", seed, 0).squeeze(&mut key_seed);
    assert!(mldsa::keygen(SET, &key_seed, &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(SET, &sk);
    let (s1, s2, t0) = (flat(&parts.s1, 5), flat(&parts.s2, 6), flat(&parts.t0, 6));
    let split = |s: &[u32], label: &str| {
        let a = uniform(label, seed, 0, s.len());
        let b = uniform(label, seed, 1, s.len());
        let c: Vec<u32> = (0..s.len()).map(|i| sub(sub(s[i], a[i]), b[i])).collect();
        [a, b, c]
    };
    let (s1_pieces, s2_pieces) = (split(&s1, "s1 pieces"), split(&s2, "s2 pieces"));
    let pk_key = PublicKey::expand(SET, &pk).unwrap();
    World {
        seed,
        pk_bytes: pk,
        pk: pk_key,
        s1,
        t0,
        s2,
        s1_pieces,
        s2_pieces,
        chi: [chi_of(seed, 0), chi_of(seed, 1)],
    }
}

fn key_held(w: &World, e: usize) -> KeyHeld {
    KeyHeld {
        own1: w.s1_pieces[e].clone(),
        own2: w.s2_pieces[e].clone(),
        common1: w.s1_pieces[2].clone(),
        common2: w.s2_pieces[2].clone(),
        t0: w.t0.clone(),
        pk: w.pk.clone(),
    }
}

fn batch_held(w: &World, e: usize) -> BatchHeld {
    let v = 1 - e;
    BatchHeld {
        sid: sid(w.seed),
        key_tags: tags::key_tags(&w.chi[v], &key_masks_of(w.seed, v), &w.s1_pieces[e], &w.s2_pieces[e]),
        chi: chi_of(w.seed, e),
        key_masks: key_masks_of(w.seed, e),
        mac_key: mac_key(w.seed),
    }
}

/// What F_prep draws for one attempt.
struct Draw {
    /// X_J in [0, 8q).
    x: [Vec<u32>; 3],
    m: [Vec<i32>; 3],
    xi2: [Vec<u32>; 3],
    g: Vec<u32>,
    w1: Vec<u32>,
    eta: [Vec<u8>; 2],
}

/// Rnd_(k, b) of three pieces: floor((I(X_A) + I(X_B) + I(X_C) + 1) / 2^b) mod k with I(X) = floor(2^b X / q).
fn rnd(x: &[Vec<u32>; 3], k: u64, b: u32) -> Vec<u32> {
    (0..x[0].len())
        .map(|i| {
            let s: u64 = (0..3).map(|j| ((x[j][i] as u64) << b) / Q as u64).sum();
            (((s + 1) >> b) % k) as u32
        })
        .collect()
}

fn draw_attempt(w: &World, t: u32) -> Draw {
    let mut x: [Vec<u32>; 3] = Default::default();
    let mut m: [Vec<i32>; 3] = Default::default();
    let mut m2: [Vec<i32>; 3] = Default::default();
    let mut u2: [Vec<u8>; 3] = Default::default();
    for j in 0..3 {
        let mut s = stream("attempt", w.seed, 3 * t as u64 + j as u64);
        let mut top = vec![0u8; NONCE_LEN];
        draw::small(&mut s, 3, &mut top);
        let mut low = vec![0u32; NONCE_LEN];
        draw::uniform(&mut s, &mut low);
        x[j] = (0..NONCE_LEN).map(|i| Q * top[i] as u32 + low[i]).collect();
        m[j] = vec![0; NONCE_LEN];
        draw::range(&mut s, MASK_LOW, MASK_VALUES, 511, &mut m[j]);
        m2[j] = vec![0; COMMIT_LEN];
        draw::range(&mut s, MASK2_LOW, MASK2_VALUES, 31, &mut m2[j]);
        u2[j] = vec![0; COMMIT_LEN];
        draw::small(&mut s, 4, &mut u2[j]);
    }
    let g = rnd(&x, 8, 16);
    let mut x2: [Vec<u32>; 3] = Default::default();
    for j in 0..3 {
        let v: Vec<u32> = (0..NONCE_LEN)
            .map(|i| {
                let a = sub(x[j][i] / 8, from_signed(m[j][i]));
                if j == 2 { sub(a, 2 * G * g[i] + G) } else { a }
            })
            .collect();
        let wv = times_a(&w.pk, &v);
        x2[j] = (0..COMMIT_LEN)
            .map(|i| {
                let big = add(wv[i], from_signed(m2[j][i])) as u64;
                let shift = if j == 2 { 8 * G as u64 } else { 0 };
                ((16 * big + u2[j][i] as u64 + shift) % (16 * Q as u64)) as u32
            })
            .collect();
    }
    let w1 = rnd(&x2, 16, 14);
    let xi2 = [0, 1, 2].map(|j| x2[j].iter().map(|v| v % Q).collect());
    let mut eta: [Vec<u8>; 2] = [vec![0; COMMIT_LEN], vec![0; COMMIT_LEN]];
    for e in 0..2 {
        draw::small(&mut stream("eta", w.seed, 2 * t as u64 + e as u64), 4, &mut eta[e]);
    }
    Draw { x, m, xi2, g, w1, eta }
}

fn held(w: &World, d: &Draw, t: u32, e: usize) -> Box<Held> {
    let v = 1 - e;
    let (k, k2) = tag_masks(w.seed, t, v);
    let (own_k, own_k2) = tag_masks(w.seed, t, e);
    let xi: Vec<u32> = d.x[e].iter().map(|x| x % Q).collect();
    let (delta, beta) = eta_key(w.seed, t, v);
    Box::new(Held {
        attempt: t,
        xi: [xi.clone(), d.x[2].iter().map(|x| x % Q).collect()],
        dither: [
            d.x[e].iter().map(|x| (x % 8) as u8).collect(),
            d.x[2].iter().map(|x| (x % 8) as u8).collect(),
        ],
        mask: [d.m[e].clone(), d.m[2].clone()],
        rounding: d.g.iter().map(|g| *g as u8).collect(),
        xi2: [d.xi2[e].clone(), d.xi2[2].clone()],
        eta: d.eta[e].clone(),
        masked: (0..COMMIT_LEN)
            .map(|i| ((d.w1[i] + d.eta[0][i] as u32 + d.eta[1][i] as u32) % 16) as u8)
            .collect(),
        eta_tag: tags::eta_tag(&delta, &beta, &d.eta[e]),
        nonce_tag: tags::plus(&w.chi[v].apply(&xi, &vec![0; COMMIT_LEN]), &k),
        commit_tag: tags::plus(&w.chi[v].apply(&vec![0; NONCE_LEN], &d.xi2[e]), &k2),
        eta_key: eta_key(w.seed, t, e),
        nonce_mask: own_k,
        commit_mask: own_k2,
    })
}

/// The nonce y = sum (Y_J - m_J) - 2 G g - G mod q of Lemma 2.
fn stock_nonce(d: &Draw) -> Vec<u32> {
    (0..NONCE_LEN)
        .map(|i| {
            let mut y = 0;
            for j in 0..3 {
                y = add(y, sub(d.x[j][i] / 8, from_signed(d.m[j][i])));
            }
            sub(y, 2 * G * d.g[i] + G)
        })
        .collect()
}

/// One pass of FIPS 204's loop (Algorithm 7, lines 11 to 30) on the nonce y: the signature, or None if it rejects.
fn stock_pass(w: &World, y: &[u32], fm: &[u8]) -> Option<Vec<u8>> {
    let p = SET.params();
    let wv = polys(&times_a(&w.pk, y));
    let w1: Vec<Poly> = (0..6).map(|r| high_bits(SET, &wv[r])).collect();
    let c_tilde = commitment_hash(SET, &mu_of(w, fm), &w1);
    let c = challenge(SET, &c_tilde);
    let cs1 = times_c(&c, &w.s1);
    let z: Vec<u32> = (0..NONCE_LEN).map(|i| add(y[i], cs1[i])).collect();
    if z.iter().any(|v| centre(*v).unsigned_abs() >= p.gamma1 - p.beta) {
        return None;
    }
    let (cs2, ct0) = (polys(&times_c(&c, &w.s2)), polys(&times_c(&c, &w.t0)));
    let mut h = [[false; 256]; MAX_K];
    for r in 0..6 {
        let low: Poly = std::array::from_fn(|j| sub(wv[r][j], cs2[r][j]));
        if low_bits(SET, &low).iter().any(|v| v.unsigned_abs() >= p.gamma2 - p.beta) {
            return None;
        }
        if ct0[r].iter().any(|v| centre(*v).unsigned_abs() >= p.gamma2) {
            return None;
        }
        let with: Poly = std::array::from_fn(|j| add(low[j], ct0[r][j]));
        h[r] = differences(&high_bits(SET, &with), &high_bits(SET, &low));
    }
    if (0..6).map(|r| weight(&h[r])).sum::<u32>() > p.omega as u32 {
        return None;
    }
    let mut sig = vec![0; SET.sig_len()];
    assert!(mldsa::encode::sig_encode(SET, &c_tilde, &polys(&z)[..MAX_L], &h, &mut sig));
    Some(sig)
}

/// The true values of an attempt: the challenge, each piece's responses, their sums and c t0.
struct Truth {
    c: Poly,
    psi: [Vec<u32>; 3],
    psi2: [Vec<u32>; 3],
    total: Vec<u32>,
    total2: Vec<u32>,
    ct0: Vec<i64>,
}

fn truth(w: &World, d: &Draw, fm: &[u8]) -> Truth {
    let c = challenge(SET, &commitment_hash(SET, &mu_of(w, fm), &polys(&d.w1)[..6]));
    let psi = [0, 1, 2].map(|j| {
        let cs = times_c(&c, &w.s1_pieces[j]);
        (0..NONCE_LEN).map(|i| add(d.x[j][i] % Q, mul(8, cs[i]))).collect::<Vec<u32>>()
    });
    let psi2 = [0, 1, 2].map(|j| {
        let cs = times_c(&c, &w.s2_pieces[j]);
        (0..COMMIT_LEN).map(|i| sub(d.xi2[j][i], mul(16, cs[i]))).collect::<Vec<u32>>()
    });
    let total = (0..NONCE_LEN).map(|i| add(add(psi[0][i], psi[1][i]), psi[2][i])).collect();
    let total2 = (0..COMMIT_LEN).map(|i| add(add(psi2[0][i], psi2[1][i]), psi2[2][i])).collect();
    let ct0 = times_c(&c, &w.t0).iter().map(|v| centre(*v) as i64).collect();
    Truth { c, psi, psi2, total, total2, ct0 }
}

/// (T1) and (T2) for every psi' from lo to hi, written apart from online.rs with the specification's numbers: the window of
/// (T1) is [512 + 16 * 196, q - 512 - 16 * 196), gamma2 = 261888 and omega = 55. It gives the two verdicts.
fn reference_t1_t2(lo: &[i64], hi: &[i64], w1: &[u32], ct0: &[i64]) -> (bool, bool) {
    let (q, g, gamma2) = (8380417i64, 523776i64, 261888i64);
    let (mut inside, mut hints) = (true, 0);
    for i in 0..COMMIT_LEN {
        inside &= lo[i] >= 3648 && hi[i] < q - 3648;
        let up = (hi[i] + w1[i] as i64 - 8 * g + 432).div_euclid(16);
        let down = -(429 - (lo[i] + w1[i] as i64 - 8 * g)).div_euclid(16);
        if up + ct0[i] > gamma2 || down + ct0[i] <= -gamma2 {
            hints += 1;
        }
    }
    (inside, hints <= 55)
}

/// (T1), (T2) and (T3) on true values; the window of (T3) is [128 + 8 * 196, q - 128 - 8 * 196).
fn reference_parts(tr: &Truth, w1: &[u32]) -> (bool, bool, bool) {
    let p2: Vec<i64> = tr.total2.iter().map(|v| *v as i64).collect();
    let (t1, t2) = reference_t1_t2(&p2, &p2, w1, &tr.ct0);
    (t1, t2, tr.total.iter().all(|v| *v >= 1696 && *v < 8380417 - 1696))
}

/// ((T1) and (T2), (T3)) on true values.
fn reference_test(tr: &Truth, w1: &[u32]) -> (bool, bool) {
    let (t1, t2, t3) = reference_parts(tr, w1);
    (t1 && t2, t3)
}

/// E1's early test, written apart from online.rs.
fn reference_early(tr: &Truth, w1: &[u32]) -> bool {
    let (mut lo, mut hi) = (vec![0; COMMIT_LEN], vec![0; COMMIT_LEN]);
    for i in 0..COMMIT_LEN {
        let k = tr.psi2[1][i] / 128;
        lo[i] = (tr.psi2[0][i] as i64 + tr.psi2[2][i] as i64 + 128 * k as i64) % Q as i64;
        hi[i] = lo[i] + if k == (Q - 1) / 128 { 0 } else { 127 };
    }
    let (t1, t2) = reference_t1_t2(&lo, &hi, w1, &tr.ct0);
    t1 && t2
}

/// Both signers' holdings for one world.
struct Parties {
    keys: [KeyHeld; 2],
    batches: [BatchHeld; 2],
}

fn parties(w: &World) -> Parties {
    Parties { keys: [key_held(w, 0), key_held(w, 1)], batches: [batch_held(w, 0), batch_held(w, 1)] }
}

/// FIPS 204's formatted message M' of a message under the context CTX.
fn formatted(message: &[u8]) -> Vec<u8> {
    [&[0, CTX.len() as u8][..], CTX, message].concat()
}

/// mu = H(tr, M').
fn mu_of(w: &World, fm: &[u8]) -> [u8; 64] {
    mldsa::hash::mu_internal(&w.pk.tr, fm)
}

/// Steps 1 and 2 of attempt t on the formatted message fm.
fn two_steps(w: &World, p: &Parties, t: u32, fm: &[u8]) -> (Started, Vec<u8>, Answered, Vec<u8>) {
    let d = draw_attempt(w, t);
    let (s1, m1) = online::start(&p.keys[0], &p.batches[0], held(w, &d, t, 0), fm).unwrap();
    let (a2, m2) = online::answer(&p.keys[1], &p.batches[1], held(w, &d, t, 1), fm, &m1).unwrap();
    (s1, m1, a2, m2)
}

#[derive(Debug, PartialEq)]
enum End {
    Closed,
    Rejected,
    Signed(Vec<u8>),
}

fn run(w: &World, p: &Parties, t: u32, fm: &[u8]) -> End {
    let (s1, _, a2, m2) = two_steps(w, p, t, fm);
    match online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() {
        Step3::Closed(_) => End::Closed,
        Step3::Opened(o, m3) => {
            let (pass, m4) = online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap();
            match online::finish(&p.keys[0], &p.batches[0], o, &m4).unwrap() {
                None => {
                    assert!(!pass);
                    End::Rejected
                }
                Some(sig) => {
                    assert!(pass);
                    End::Signed(sig)
                }
            }
        }
    }
}

/// Counts over attempts: all, passes of (T1, T2) and of (T3) on true values, E1's openings and E2's releases.
#[derive(Default, Debug)]
struct Counts {
    attempts: u32,
    t1_t2: u32,
    t3: u32,
    opened: u32,
    released: u32,
}

/// Runs attempt t and checks it against the truth: E1 opens exactly when the early test passes, E2 releases exactly
/// when the test passes, and any pass of the test is a pass of FIPS 204's loop on nonce y with the same w1 (Lemma 2),
/// whose signature is the protocol's, byte for byte.
fn checked(w: &World, p: &Parties, t: u32, fm: &[u8], counts: &mut Counts) -> Option<Vec<u8>> {
    let d = draw_attempt(w, t);
    let tr = truth(w, &d, fm);
    let (t1_t2, t3) = reference_test(&tr, &d.w1);
    let early = reference_early(&tr, &d.w1);
    assert!(!early || t1_t2, "the early test passed where the test fails");
    let stock = stock_pass(w, &stock_nonce(&d), fm);
    if t1_t2 && t3 {
        let sig = stock.as_ref().expect("Lemma 2: a passing test is a stock pass");
        assert_eq!(
            &sig[..48],
            &commitment_hash(SET, &mu_of(w, fm), &polys(&d.w1)[..6])[..48],
            "Lemma 2: the same w1"
        );
    }
    let end = run(w, p, t, fm);
    counts.attempts += 1;
    counts.t1_t2 += t1_t2 as u32;
    counts.t3 += t3 as u32;
    counts.opened += (end != End::Closed) as u32;
    assert_eq!(end != End::Closed, early, "attempt {t}: E1's early test");
    match end {
        End::Closed => None,
        End::Rejected => {
            assert!(!(t1_t2 && t3), "attempt {t}: a passing test was rejected");
            None
        }
        End::Signed(sig) => {
            counts.released += 1;
            assert!(t1_t2 && t3, "attempt {t}: a failing test was released");
            assert_eq!(Some(&sig), stock.as_ref(), "attempt {t}: Lemma 2, byte for byte");
            Some(sig)
        }
    }
}

#[test]
fn signatures_are_stock_passes_and_verify() {
    let w = world(1);
    let p = parties(&w);
    let mut counts = Counts::default();
    let mut t = 0;
    for n in 0..24u32 {
        let message = format!("message {n}");
        let fm = formatted(message.as_bytes());
        loop {
            let sig = checked(&w, &p, t, &fm, &mut counts);
            t += 1;
            if let Some(sig) = sig {
                assert_verifies(&w.pk_bytes, CTX, message.as_bytes(), &sig);
                break;
            }
            assert!(t < 100_000);
        }
    }
    eprintln!("{counts:?}");
}

/// The pass rates over 3,000 attempts, against the windows of section 6 on uniform values. (T3) passes when 1280
/// values miss 2 * 1696 of the q residues, (1 - 3392 / q)^1280 = 0.596, on true values and among the attempts that E2
/// tests. E1 opens when 1536 intervals of 128 values lie in the window of (T1), (1 - (2 * 3648 + 127) / q)^1536 =
/// 0.256, and the count of (T2) passes, which it almost always does then. Each rate stays within four standard
/// deviations. Run with NUNATAK_ATTEMPTS=N for more.
#[test]
fn pass_rates_match_the_windows_of_the_test() {
    let n: u32 = std::env::var("NUNATAK_ATTEMPTS").ok().and_then(|v| v.parse().ok()).unwrap_or(3000);
    let w = world(2);
    let p = parties(&w);
    let mut counts = Counts::default();
    for t in 0..n {
        let fm = formatted(format!("rate {t}").as_bytes());
        checked(&w, &p, t, &fm, &mut counts);
    }
    let f = |a: u32, b: u32| a as f64 / b as f64;
    let (t1_t2, t3) = (f(counts.t1_t2, counts.attempts), f(counts.t3, counts.attempts));
    let (opened, released) = (f(counts.opened, counts.attempts), f(counts.released, counts.opened));
    eprintln!(
        "{} attempts: (T1, T2) {t1_t2:.4}, (T3) {t3:.4}, opened by E1 {opened:.4}, released of those opened {released:.4}",
        counts.attempts
    );
    let near = |x: f64, p: f64, n: u32| (x - p).abs() < 4.0 * (p * (1.0 - p) / n as f64).sqrt();
    let inside = |missed: u32, values: usize| (1.0 - missed as f64 / Q as f64).powi(values as i32);
    let (early, nonce) = (inside(2 * T1_LOW + 127, COMMIT_LEN), inside(2 * T3_LOW, NONCE_LEN));
    assert!(near(opened, early, counts.attempts), "E1 opens at {opened:.4}, against {early:.4}");
    assert!(near(t3, nonce, counts.attempts), "(T3) passes at {t3:.4}, against {nonce:.4}");
    assert!(near(released, nonce, counts.opened), "E2 releases at {released:.4} of those opened");
}

/// Packs values low bit first, as online.rs does.
fn pack(values: &[u32], bits: u32) -> Vec<u8> {
    let (mut out, mut held, mut have) = (Vec::new(), 0u64, 0);
    for v in values {
        held |= (*v as u64) << have;
        have += bits;
        while have >= 8 {
            out.push(held as u8);
            held >>= 8;
            have -= 8;
        }
    }
    out
}

/// A message whose body a cheating signer chose, with the MAC under seed C that the cheater holds.
fn reseal(w: &World, t: u32, fm: &[u8], earlier: &[&[u8]], step: u8, body: &[u8]) -> Vec<u8> {
    let mut transcript = online::transcript(&sid(w.seed), t, fm);
    for m in earlier {
        transcript.extend_from_slice(m);
    }
    transcript.extend_from_slice(body);
    [body, &online::mac(&mac_key(w.seed), step, &transcript)[..]].concat()
}

/// The tag that the dealer's values give signer e on its response: nonce tag + commit tag + sum c_k U_k.
fn tau(w: &World, p: &Parties, d: &Draw, tr: &Truth, t: u32, e: usize) -> Vec<u8> {
    let h = held(w, d, t, e);
    let tag =
        tags::plus(&tags::plus(&h.nonce_tag, &h.commit_tag), &tags::combine(&tr.c, &p.batches[e].key_tags));
    let mut bytes = Vec::new();
    tags::encode(&tag, &mut bytes);
    bytes
}

fn body3(psi2: &[u32], psi: &[u32], tag: &[u8]) -> Vec<u8> {
    [pack(psi2, 23), pack(psi, 23), tag.to_vec()].concat()
}

fn release(psi2: &[u32], psi: &[u32], tag: &[u8], d: &Draw) -> Vec<u8> {
    let low: Vec<u32> = psi2.iter().map(|v| v % 128).collect();
    let dither: Vec<u32> = d.x[1].iter().map(|x| x % 8).collect();
    let mask: Vec<u32> = d.m[1].iter().map(|m| (m - MASK_LOW) as u32).collect();
    [vec![1], pack(&low, 7), pack(psi, 23), tag.to_vec(), pack(&dither, 3), pack(&mask, 9)].concat()
}

/// The values of one piece that move the sum of the three pieces to the target in every place, given the other two.
fn moved(others: &[&[u32]], target: &[u32]) -> Vec<u32> {
    (0..target.len()).map(|i| sub(sub(target[i], others[0][i]), others[1][i])).collect()
}

/// A tag's 27 bytes with one added to row r, mod q.
fn bumped(tag: &[u8], r: usize) -> Vec<u8> {
    let mut t = tags::decode(tag, 0).unwrap();
    t[r] = add(t[r], 1);
    let mut out = Vec::new();
    tags::encode(&t, &mut out);
    out
}

/// The first attempt from "from" on whose true values meet the condition.
fn find(w: &World, fm: &[u8], from: u32, want: impl Fn(&Truth, &Draw) -> bool) -> u32 {
    (from..from + 10_000)
        .find(|t| {
            let d = draw_attempt(w, *t);
            want(&truth(w, &d, fm), &d)
        })
        .unwrap()
}

/// A psi' that passes (T1) and (T2) everywhere: V = psi' + w1 - 8 G is 0, so no hint can be forced.
fn calm_psi2(d: &Draw) -> Vec<u32> {
    d.w1.iter().map(|w1| 8 * G - w1).collect()
}

/// E1's early test, (T1) with (T2), and (T3), on true values.
fn verdicts(tr: &Truth, d: &Draw) -> (bool, bool, bool) {
    let (a, b) = reference_test(tr, &d.w1);
    (reference_early(tr, &d.w1), a, b)
}

#[test]
fn a_cheating_first_signer_cannot_move_a_rejected_attempt_into_the_window() {
    let w = world(3);
    let p = parties(&w);
    let fm = formatted(b"cheat");
    // psi' fails (T1) or (T2): the cheater moves psi' and psi to the middle of the window.
    let t = find(&w, &fm, 0, |tr, d| !verdicts(tr, d).1);
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    let psi2 = moved(&[&tr.psi2[1], &tr.psi2[2]], &calm_psi2(&d));
    let psi = moved(&[&tr.psi[1], &tr.psi[2]], &vec![Q / 2; NONCE_LEN]);
    let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
    let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&psi2, &psi, &tau(&w, &p, &d, &tr, t, 0)));
    assert_eq!(online::test(&p.keys[1], &p.batches[1], a2, &m3).err(), Some(Abort::Tag));
    let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
    let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&tr.psi2[0], &tr.psi[0], &tau(&w, &p, &d, &tr, t, 0)));
    assert!(
        !online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap().0,
        "the twin with true values is rejected"
    );
    // psi' passes and psi fails (T3): the cheater moves psi alone.
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d) == (true, true, false));
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    let psi = moved(&[&tr.psi[1], &tr.psi[2]], &vec![Q / 2; NONCE_LEN]);
    let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
    let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&tr.psi2[0], &psi, &tau(&w, &p, &d, &tr, t, 0)));
    assert_eq!(online::test(&p.keys[1], &p.batches[1], a2, &m3).err(), Some(Abort::Tag));
    let (s1, m1, a2, m2) = two_steps(&w, &p, t, &fm);
    let Step3::Opened(_, m3) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
        panic!("closed")
    };
    assert_eq!(
        m3,
        reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&tr.psi2[0], &tr.psi[0], &tau(&w, &p, &d, &tr, t, 0)))
    );
    assert!(
        !online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap().0,
        "the twin with true values is rejected"
    );
    // Each of the nine rows of tau_A counts.
    for r in 0..9 {
        let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
        let body = body3(&tr.psi2[0], &tr.psi[0], &bumped(&tau(&w, &p, &d, &tr, t, 0), r));
        let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body);
        assert_eq!(
            online::test(&p.keys[1], &p.batches[1], a2, &m3).err(),
            Some(Abort::Tag),
            "row {r} of tau_A"
        );
    }
}

/// The state of E1 after step 3 and the messages so far, for an attempt that E1 opens.
fn three_steps(w: &World, p: &Parties, t: u32, fm: &[u8]) -> (online::Opened, [Vec<u8>; 3]) {
    let (s1, m1, _, m2) = two_steps(w, p, t, fm);
    let Step3::Opened(o, m3) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
        panic!("closed")
    };
    (o, [m1, m2, m3])
}

fn finish_with(w: &World, p: &Parties, t: u32, fm: &[u8], body: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
    let (o, [m1, m2, m3]) = three_steps(w, p, t, fm);
    let m4 = reseal(w, t, fm, &[&m1, &m2, &m3], 4, body);
    online::finish(&p.keys[0], &p.batches[0], o, &m4)
}

#[test]
fn a_cheating_second_signer_cannot_release_a_rejected_attempt_or_change_its_values() {
    let w = world(4);
    let p = parties(&w);
    let fm = formatted(b"cheat");
    // (T3) fails: the cheater moves psi into the window and releases.
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d) == (true, true, false));
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    let tag = tau(&w, &p, &d, &tr, t, 1);
    let psi = moved(&[&tr.psi[0], &tr.psi[2]], &vec![Q / 2; NONCE_LEN]);
    assert_eq!(finish_with(&w, &p, t, &fm, &release(&tr.psi2[1], &psi, &tag, &d)).err(), Some(Abort::Tag));
    let twin = finish_with(&w, &p, t, &fm, &release(&tr.psi2[1], &tr.psi[1], &tag, &d));
    assert_eq!(twin.err(), Some(Abort::Verify), "the twin with true values fails E1's own test");
    // The test passes: each one-off change of a value is refused, and the twin signs.
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d) == (true, true, true));
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    let tag = tau(&w, &p, &d, &tr, t, 1);
    let sig = finish_with(&w, &p, t, &fm, &release(&tr.psi2[1], &tr.psi[1], &tag, &d)).unwrap().unwrap();
    assert_verifies(&w.pk_bytes, CTX, b"cheat", &sig);
    let mut psi = tr.psi[1].clone();
    psi[700] = add(psi[700], 1);
    assert_eq!(finish_with(&w, &p, t, &fm, &release(&tr.psi2[1], &psi, &tag, &d)).err(), Some(Abort::Tag));
    let mut psi2 = tr.psi2[1].clone();
    psi2[900] ^= 1;
    assert_eq!(finish_with(&w, &p, t, &fm, &release(&psi2, &tr.psi[1], &tag, &d)).err(), Some(Abort::Tag));
    for r in 0..9 {
        let body = release(&tr.psi2[1], &tr.psi[1], &bumped(&tag, r), &d);
        assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Tag), "row {r} of tau_B");
    }
    // A false dither of B fails the exact division by 8, and a false mask gives no signature that verifies.
    for place in [0, 333, 1279] {
        let mut false_u = draw_attempt(&w, t);
        false_u.x[1][place] = (false_u.x[1][place] & !7) | ((false_u.x[1][place] + 1) & 7);
        let body = release(&tr.psi2[1], &tr.psi[1], &tag, &false_u);
        assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Verify), "u_B at {place}");
        let mut false_m = draw_attempt(&w, t);
        false_m.m[1][place] = if false_m.m[1][place] == 170 { 169 } else { false_m.m[1][place] + 1 };
        let body = release(&tr.psi2[1], &tr.psi[1], &tag, &false_m);
        assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Verify), "m_B at {place}");
    }
}

#[test]
fn a_changed_eta_another_message_or_a_replay_is_refused() {
    let w = world(5);
    let p = parties(&w);
    let fm = formatted(b"eta");
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d).0);
    let u = find(&w, &fm, t + 1, |tr, d| verdicts(tr, d).0);
    let d = draw_attempt(&w, t);
    // eta_A changed in one value, under the dealer's tag on the true one.
    let (_, m1) = online::start(&p.keys[0], &p.batches[0], held(&w, &d, t, 0), &fm).unwrap();
    let mut body = m1[..800].to_vec();
    body[17] ^= 0x10;
    let false_m1 = reseal(&w, t, &fm, &[], 1, &body);
    let refused = online::answer(&p.keys[1], &p.batches[1], held(&w, &d, t, 1), &fm, &false_m1);
    assert_eq!(refused.err(), Some(Abort::Tag));
    assert!(online::answer(&p.keys[1], &p.batches[1], held(&w, &d, t, 1), &fm, &m1).is_ok());
    // eta_B changed in one value.
    let (s1, m1, _, m2) = two_steps(&w, &p, t, &fm);
    let mut body = m2[..3872].to_vec();
    body[400] ^= 0x01;
    let false_m2 = reseal(&w, t, &fm, &[&m1], 2, &body);
    assert_eq!(online::open(&p.keys[0], &p.batches[0], s1, &false_m2).err(), Some(Abort::Tag));
    // Another message at E2.
    let (_, m1) = online::start(&p.keys[0], &p.batches[0], held(&w, &d, t, 0), &fm).unwrap();
    let other = formatted(b"another message");
    let refused = online::answer(&p.keys[1], &p.batches[1], held(&w, &d, t, 1), &other, &m1);
    assert_eq!(refused.err(), Some(Abort::Mac));
    // Messages of attempt t fed to attempt u.
    let (_, [m1, m2, m3]) = three_steps(&w, &p, t, &fm);
    let du = draw_attempt(&w, u);
    let refused = online::answer(&p.keys[1], &p.batches[1], held(&w, &du, u, 1), &fm, &m1);
    assert_eq!(refused.err(), Some(Abort::Mac));
    let (su, _, au, _) = two_steps(&w, &p, u, &fm);
    assert_eq!(online::open(&p.keys[0], &p.batches[0], su, &m2).err(), Some(Abort::Mac));
    assert_eq!(online::test(&p.keys[1], &p.batches[1], au, &m3).err(), Some(Abort::Mac));
    // A state of one batch given another batch's holdings, or another key.
    let q = parties(&world(6));
    let (su, _, _, m2) = two_steps(&w, &p, u, &fm);
    assert_eq!(online::open(&p.keys[0], &q.batches[0], su, &m2).err(), Some(Abort::Order));
    let (su, _, _, m2) = two_steps(&w, &p, u, &fm);
    assert_eq!(online::open(&q.keys[0], &p.batches[0], su, &m2).err(), Some(Abort::Order));
}

/// Replays attempt t up to the call that takes message k (1 to 4), and gives that call these bytes.
fn feed(w: &World, p: &Parties, t: u32, fm: &[u8], k: usize, bytes: &[u8]) -> Result<(), Abort> {
    let d = draw_attempt(w, t);
    let (s1, m1) = online::start(&p.keys[0], &p.batches[0], held(w, &d, t, 0), fm).unwrap();
    let h2 = held(w, &d, t, 1);
    if k == 1 {
        return online::answer(&p.keys[1], &p.batches[1], h2, fm, bytes).map(|_| ());
    }
    let (a2, m2) = online::answer(&p.keys[1], &p.batches[1], h2, fm, &m1).unwrap();
    if k == 2 {
        return online::open(&p.keys[0], &p.batches[0], s1, bytes).map(|_| ());
    }
    let Step3::Opened(o, m3) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
        panic!("closed")
    };
    if k == 3 {
        return online::test(&p.keys[1], &p.batches[1], a2, bytes).map(|_| ());
    }
    online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap();
    online::finish(&p.keys[0], &p.batches[0], o, bytes).map(|_| ())
}

/// The four messages of an attempt that E1 opens.
fn honest(w: &World, p: &Parties, t: u32, fm: &[u8]) -> [Vec<u8>; 4] {
    let (s1, m1, a2, m2) = two_steps(w, p, t, fm);
    let Step3::Opened(_, m3) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
        panic!("closed")
    };
    let (_, m4) = online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap();
    [m1, m2, m3, m4]
}

/// Each message of an attempt that meets the condition, cut, extended or with a bit flipped, is refused.
fn damaged_messages_are_refused(seed: u64, want: impl Fn(&Truth, &Draw) -> bool) {
    let w = world(seed);
    let p = parties(&w);
    let fm = formatted(b"damage");
    let t = find(&w, &fm, 0, want);
    let messages = honest(&w, &p, t, &fm);
    for k in 1..=4 {
        let m = &messages[k - 1];
        assert!(feed(&w, &p, t, &fm, k, m).is_ok(), "message {k} as sent");
        for cut in [0, 1, m.len() / 2, m.len() - 1] {
            assert_eq!(
                feed(&w, &p, t, &fm, k, &m[..cut]).err(),
                Some(Abort::Malformed),
                "message {k} cut to {cut}"
            );
        }
        let longer = [&m[..], &[0]].concat();
        assert_eq!(feed(&w, &p, t, &fm, k, &longer).err(), Some(Abort::Malformed), "message {k} extended");
        let bits = 8 * m.len();
        let mut places: Vec<usize> = (0..40).map(|i| (i * bits / 40 + i % 8) % bits).collect();
        places.extend([1, 7, bits - 1, bits - 8 * 32, bits - 8 * 32 - 1]);
        if bits < 1000 {
            places = (0..bits).collect();
        }
        for place in places {
            let mut flipped = m.clone();
            flipped[place / 8] ^= 1 << (place % 8);
            let got = feed(&w, &p, t, &fm, k, &flipped);
            let want = if k == 4 && place < 8 { Abort::Malformed } else { Abort::Mac };
            assert_eq!(got.err(), Some(want), "message {k}, bit {place} flipped");
        }
    }
}

#[test]
fn each_damaged_message_of_a_release_is_refused_without_a_panic() {
    damaged_messages_are_refused(7, |tr, d| verdicts(tr, d) == (true, true, true));
}

#[test]
fn each_damaged_message_of_a_reject_is_refused_without_a_panic() {
    damaged_messages_are_refused(8, |tr, d| verdicts(tr, d) == (true, true, false));
}

#[test]
fn the_second_signer_rejects_an_attempt_that_fails_only_t2() {
    let w = world(12);
    let p = parties(&w);
    let fm = formatted(b"edge");
    // (T1) and (T3) pass and (T2) fails; E1's early test would close it, so E1 here sends message 3 regardless.
    let t = find(&w, &fm, 0, |tr, d| reference_parts(tr, &d.w1) == (true, false, true));
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    assert!(!reference_early(&tr, &d.w1));
    let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
    let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&tr.psi2[0], &tr.psi[0], &tau(&w, &p, &d, &tr, t, 0)));
    let (pass, m4) = online::test(&p.keys[1], &p.batches[1], a2, &m3).unwrap();
    assert!(!pass && m4.len() == online::REJECT && m4[0] == 0);
    // The twin: an attempt that passes all three is released.
    let t = find(&w, &fm, 0, |tr, d| reference_parts(tr, &d.w1) == (true, true, true));
    let [_, _, _, m4] = honest(&w, &p, t, &fm);
    assert_eq!((m4.len(), m4[0]), (online::RELEASE, 1));
}

#[test]
fn values_out_of_range_under_a_good_mac_are_malformed() {
    let w = world(9);
    let p = parties(&w);
    let fm = formatted(b"range");
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d) == (true, true, true));
    let d = draw_attempt(&w, t);
    let tr = truth(&w, &d, &fm);
    // A top value of 65473 in message 2.
    let (s1, m1, _, m2) = two_steps(&w, &p, t, &fm);
    let mut body = m2[..3872].to_vec();
    body[800..802].copy_from_slice(&65473u16.to_le_bytes());
    let m2 = reseal(&w, t, &fm, &[&m1], 2, &body);
    assert_eq!(online::open(&p.keys[0], &p.batches[0], s1, &m2).err(), Some(Abort::Malformed));
    // q in place of an entry of psi'_A, of psi_A or of a row of tau_A.
    let q_bytes = [0x01, 0xe0, 0x7f];
    for part in 0..3 {
        let (mut psi2, mut psi, mut tag) =
            (tr.psi2[0].clone(), tr.psi[0].clone(), tau(&w, &p, &d, &tr, t, 0));
        match part {
            0 => psi2[7] = Q,
            1 => psi[7] = Q,
            _ => tag[24..27].copy_from_slice(&q_bytes),
        }
        let (_, m1, a2, m2) = two_steps(&w, &p, t, &fm);
        let m3 = reseal(&w, t, &fm, &[&m1, &m2], 3, &body3(&psi2, &psi, &tag));
        assert_eq!(
            online::test(&p.keys[1], &p.batches[1], a2, &m3).err(),
            Some(Abort::Malformed),
            "part {part}"
        );
    }
    // q in place of an entry of psi_B or of a row of tau_B, or a mask value of 342, in a release.
    let tag = tau(&w, &p, &d, &tr, t, 1);
    let mut psi = tr.psi[1].clone();
    psi[1000] = Q;
    let body = release(&tr.psi2[1], &psi, &tag, &d);
    assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Malformed));
    let mut high = tag.clone();
    high[0..3].copy_from_slice(&q_bytes);
    let body = release(&tr.psi2[1], &tr.psi[1], &high, &d);
    assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Malformed));
    let mut wide = draw_attempt(&w, t);
    wide.m[1][3] = 171;
    let body = release(&tr.psi2[1], &tr.psi[1], &tag, &wide);
    assert_eq!(finish_with(&w, &p, t, &fm, &body).err(), Some(Abort::Malformed));
}

#[test]
fn another_sid_under_the_same_mac_key_a_replayed_reply_or_another_batch_is_refused() {
    let w = world(10);
    let p = parties(&w);
    let fm = formatted(b"sid");
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d).0);
    let u = find(&w, &fm, t + 1, |tr, d| verdicts(tr, d).0);
    // E2's holdings under another sid with the same MAC key.
    let mut other = batch_held(&w, 1);
    other.sid[0] ^= 1;
    let d = draw_attempt(&w, t);
    let (_, m1) = online::start(&p.keys[0], &p.batches[0], held(&w, &d, t, 0), &fm).unwrap();
    assert_eq!(online::answer(&p.keys[1], &other, held(&w, &d, t, 1), &fm, &m1).err(), Some(Abort::Mac));
    // Message 4 of attempt t given to attempt u.
    let [_, _, _, m4] = honest(&w, &p, t, &fm);
    let (ou, _) = three_steps(&w, &p, u, &fm);
    assert_eq!(online::finish(&p.keys[0], &p.batches[0], ou, &m4).err(), Some(Abort::Mac));
    // Steps 4 and 5 given another batch's holdings.
    let q = parties(&world(6));
    let (s1, _, a2, m2) = two_steps(&w, &p, t, &fm);
    let Step3::Opened(o, m3) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
        panic!("closed")
    };
    assert_eq!(online::test(&p.keys[1], &q.batches[1], a2, &m3).err(), Some(Abort::Order));
    assert_eq!(online::finish(&p.keys[0], &q.batches[0], o, &m4).err(), Some(Abort::Order));
}

#[test]
fn a_close_and_a_skip_are_checked_under_the_mac() {
    let w = world(11);
    let p = parties(&w);
    let fm = formatted(b"close");
    // A close of an attempt that E1 closes, as sent, with a bit flipped, cut, and given to another attempt.
    let t = find(&w, &fm, 0, |tr, d| !verdicts(tr, d).0);
    let u = find(&w, &fm, t + 1, |tr, d| !verdicts(tr, d).0);
    let closing = |t: u32| {
        let (s1, _, a2, m2) = two_steps(&w, &p, t, &fm);
        let Step3::Closed(close) = online::open(&p.keys[0], &p.batches[0], s1, &m2).unwrap() else {
            panic!("opened")
        };
        (a2, close)
    };
    let (a2, close) = closing(t);
    assert_eq!(close.len(), 32);
    assert!(online::close(&p.keys[1], &p.batches[1], a2, &close).is_ok());
    let mut flipped = close.clone();
    flipped[31] ^= 0x80;
    assert_eq!(online::close(&p.keys[1], &p.batches[1], closing(t).0, &flipped).err(), Some(Abort::Mac));
    assert_eq!(
        online::close(&p.keys[1], &p.batches[1], closing(t).0, &close[..31]).err(),
        Some(Abort::Malformed)
    );
    assert_eq!(online::close(&p.keys[1], &p.batches[1], closing(u).0, &close).err(), Some(Abort::Mac));
    // A skip of an attempt that E1 opens, as sent and with a bit flipped.
    let t = find(&w, &fm, 0, |tr, d| verdicts(tr, d).0);
    let skipping = || {
        let (o, [_, _, m3]) = three_steps(&w, &p, t, &fm);
        let (_, _, a2, _) = two_steps(&w, &p, t, &fm);
        (o, online::skip(&p.keys[1], &p.batches[1], a2, &m3).unwrap())
    };
    let (o, skip) = skipping();
    assert_eq!(skip.len(), 32);
    assert!(online::skipped(&p.keys[0], &p.batches[0], o, &skip).is_ok());
    let (o, mut skip) = skipping();
    skip[0] ^= 1;
    assert_eq!(online::skipped(&p.keys[0], &p.batches[0], o, &skip).err(), Some(Abort::Mac));
    // A damaged message 3 is not skipped.
    let (_, [_, _, mut m3]) = three_steps(&w, &p, t, &fm);
    m3[100] ^= 1;
    let (_, _, a2, _) = two_steps(&w, &p, t, &fm);
    assert_eq!(online::skip(&p.keys[1], &p.batches[1], a2, &m3).err(), Some(Abort::Mac));
}
