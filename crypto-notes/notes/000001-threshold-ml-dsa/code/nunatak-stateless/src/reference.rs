//! A signer in the clear from all four parties' keys, for tests and vectors: sig(mu) of the specification's
//! Algorithm 6, computed from the four seeds and the whole key, with no session. Whatever roles and triples the
//! protocol uses, it must give this signature.
//!
//! For nonce nu = 0, 1, ... below 1024, each seed k_j gives its piece X_j, and g = floor((sum_j I_17(X_j) + 1) /
//! 2^17) mod 8. For attempt a = 0, 1, ... below 1024, each seed gives its masks and its commitment piece X'_j, the
//! shift X'_sh of g is a fifth summand, w1 = floor((sum of the five I_15(X'_j) + 2) / 2^15) mod 16, and psi' is
//! the sum of the five xi'_j minus 16 c s2. The first attempt that passes (T1) and (T2) is a*(nu). The nonce fails if
//! there is none, or if psi = sum_j xi_j + 8 c s1 then fails (T3). The first nonce that does not fail gives z and
//! the signature.
use crate::keys::{Keys, PIECE_LEN};
use crate::oracle::{Key, View};
use crate::params::{COMMIT_LEN, LIMIT, NONCE_LEN, PARTIES};
use crate::pieces::{Masks, Nonce, commit_piece, index, shift};
use crate::sign::{self, Low};
use mldsa::Poly;
use mldsa::ring::{add, mul, reduce, sub};
use zeroize::Zeroize;

/// The whole key in the clear: the four seeds, s as the sum of the four pieces, and kd.
struct Whole {
    seeds: [Key; 4],
    s: Vec<u32>,
    kd: View,
}

impl Drop for Whole {
    fn drop(&mut self) {
        self.seeds.zeroize();
        self.s.zeroize();
    }
}

/// The whole key. Seed j and piece j are read from the keys at place j + 1 mod 4, which party j + 1 holds; None if
/// those keys lack piece j, as when they are party j's.
fn gather(keys: &[Keys; 4]) -> Option<Whole> {
    let mut fits = true;
    for j in 0..PARTIES {
        if keys[(j + 1) % PARTIES].pieces[j].len() != PIECE_LEN {
            fits = false;
        }
    }
    if !fits {
        return None;
    }
    let mut whole = Whole { seeds: [[0; 32]; 4], s: vec![0; PIECE_LEN], kd: keys[0].kd };
    for j in 0..PARTIES {
        let holder = &keys[(j + 1) % PARTIES];
        whole.seeds[j] = holder.seeds[j];
        for i in 0..PIECE_LEN {
            whole.s[i] = add(whole.s[i], holder.pieces[j][i]);
        }
    }
    Some(whole)
}

/// The four pieces of one nonce, and what they give: the rounding g, the sum of the xi_j, and the shift X'_sh.
struct NonceSum {
    pieces: [Nonce; 4],
    g: Vec<u8>,
    xi: Vec<u32>,
    shift: Vec<u64>,
}

impl Drop for NonceSum {
    fn drop(&mut self) {
        self.xi.zeroize();
    }
}

/// Nonce nu of mu.
fn nonce(key: &Keys, whole: &Whole, mu: &[u8; 64], nu: u32) -> NonceSum {
    let pieces = [
        Nonce::expand(&whole.seeds[0], &whole.kd, mu, nu),
        Nonce::expand(&whole.seeds[1], &whole.kd, mu, nu),
        Nonce::expand(&whole.seeds[2], &whole.kd, mu, nu),
        Nonce::expand(&whole.seeds[3], &whole.kd, mu, nu),
    ];
    let mut g = vec![0; NONCE_LEN];
    let mut xi = vec![0; NONCE_LEN];
    for i in 0..NONCE_LEN {
        g[i] = nonce_rounding(&[pieces[0].x(i), pieces[1].x(i), pieces[2].x(i), pieces[3].x(i)]);
    }
    for j in 0..PARTIES {
        let mut part = pieces[j].xi();
        for i in 0..NONCE_LEN {
            xi[i] = add(xi[i], part[i]);
        }
        part.zeroize();
    }
    let shift = shift(&key.public.a, &g);
    NonceSum { pieces, g, xi, shift }
}

/// g = floor((sum_j I_17(X_j) + 1) / 2^17) mod 8, for the four pieces X_j in [0, 8 q) of one coordinate.
fn nonce_rounding(x: &[u64; 4]) -> u8 {
    let mut sum = 1;
    for j in 0..PARTIES {
        sum += index(x[j], 17);
    }
    ((sum >> 17) & 7) as u8
}

/// w1 = floor((sum I_15(X'_j) + 2) / 2^15) mod 16, for the five summands X'_j in [0, 16 q) of one coordinate: the
/// public shift and the four pieces.
fn commit_rounding(x: &[u64; 5]) -> u8 {
    let mut sum = 2;
    for j in 0..5 {
        sum += index(x[j], 15);
    }
    ((sum >> 15) & 15) as u8
}

/// One attempt on a nonce: the four pieces of masks, w1, the challenge, c s1, psi' and the verdict of (T1) and (T2).
struct Attempt {
    masks: [Masks; 4],
    w1: Vec<u8>,
    c_tilde: Vec<u8>,
    c: Poly,
    cs1: Vec<u32>,
    psi2: Vec<u32>,
    low: Low,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.cs1.zeroize();
        self.psi2.zeroize();
    }
}

/// Attempt a on nonce nu of mu.
fn attempt(key: &Keys, whole: &Whole, mu: &[u8; 64], n: &NonceSum, nu: u32, a: u32) -> Attempt {
    let masks = [
        Masks::expand(&whole.seeds[0], &whole.kd, mu, nu, a),
        Masks::expand(&whole.seeds[1], &whole.kd, mu, nu, a),
        Masks::expand(&whole.seeds[2], &whole.kd, mu, nu, a),
        Masks::expand(&whole.seeds[3], &whole.kd, mu, nu, a),
    ];
    let mut x = [
        n.shift.clone(),
        commit_piece(&key.public.a, &n.pieces[0], &masks[0]),
        commit_piece(&key.public.a, &n.pieces[1], &masks[1]),
        commit_piece(&key.public.a, &n.pieces[2], &masks[2]),
        commit_piece(&key.public.a, &n.pieces[3], &masks[3]),
    ];
    let mut w1 = vec![0; COMMIT_LEN];
    let mut xi2 = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        w1[i] = commit_rounding(&[x[0][i], x[1][i], x[2][i], x[3][i], x[4][i]]);
        for j in 0..5 {
            xi2[i] = add(xi2[i], reduce(x[j][i]));
        }
    }
    x.zeroize();
    let (c_tilde, c) = sign::challenge(mu, &w1);
    let (cs1, mut cs2) = sign::times_c(&c, &whole.s);
    let mut psi2 = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        psi2[i] = sub(xi2[i], mul(16, cs2[i]));
    }
    cs2.zeroize();
    xi2.zeroize();
    let low = sign::low_test(&psi2, &w1, &sign::ct0(&c, &key.t0));
    Attempt { masks, w1, c_tilde, c, cs1, psi2, low }
}

/// What a nonce gives.
enum Outcome {
    /// The nonce fails: no attempt passes (T1) and (T2), or the first that does fails (T3).
    Fails,
    /// The signature, with its attempt.
    Signs(Vec<u8>, u32),
    /// An attempt passed all three tests and did not give a signature, which Lemma 2 of proofs/stateless-four.md
    /// rules out.
    Broken,
}

/// Tests (T3) on the attempt a*(nu), and forms z and the signature if it passes.
fn finish(key: &Keys, n: &NonceSum, at: &Attempt, a: u32) -> Outcome {
    let mut psi = vec![0; NONCE_LEN];
    for i in 0..NONCE_LEN {
        psi[i] = add(n.xi[i], mul(8, at.cs1[i]));
    }
    if sign::high_test(&psi).is_some() {
        psi.zeroize();
        return Outcome::Fails;
    }
    let mut dithers = Vec::with_capacity(PARTIES * NONCE_LEN);
    let mut masks = Vec::with_capacity(PARTIES * NONCE_LEN);
    for j in 0..PARTIES {
        for i in 0..NONCE_LEN {
            dithers.push(n.pieces[j].dither[i] as u32);
            masks.push(at.masks[j].mask[i]);
        }
    }
    let z = sign::response(&psi, &n.g, &dithers, &masks);
    psi.zeroize();
    dithers.zeroize();
    masks.zeroize();
    signed(key, at, z, a)
}

/// The outcome of a response: the signature, or Broken if there is none.
fn signed(key: &Keys, at: &Attempt, z: Option<Vec<i32>>, a: u32) -> Outcome {
    match z {
        Some(z) => match sign::signature(&key.public, &at.c_tilde, &at.c, &z, &at.w1) {
            Some(sig) => Outcome::Signs(sig, a),
            None => Outcome::Broken,
        },
        None => Outcome::Broken,
    }
}

/// Nonce nu: its attempts in order up to a*(nu), then (T3).
fn try_nonce(key: &Keys, whole: &Whole, mu: &[u8; 64], nu: u32) -> Outcome {
    let n = nonce(key, whole, mu, nu);
    let mut outcome = Outcome::Fails;
    let mut searching = true;
    let mut a = 0;
    while searching && a < LIMIT {
        let at = attempt(key, whole, mu, &n, nu, a);
        if at.low == Low::Pass {
            outcome = finish(key, &n, &at, a);
            searching = false;
        }
        a += 1;
    }
    outcome
}

/// sig(mu) for the formatted message M' of FIPS 204, from the four parties' keys of one dealing, party i's at place
/// i: the signature with its nonce nu* and attempt a*(nu*). None if some place j + 1 mod 4 lacks piece j, if
/// no nonce below 1024 signs, or if an accepted attempt gives no signature.
pub fn sign_in_clear(keys: &[Keys; 4], formatted: &[u8]) -> Option<(Vec<u8>, u32, u32)> {
    let whole = gather(keys)?;
    let key = &keys[0];
    let mu = sign::mu(&key.tr(), formatted);
    let mut result = None;
    let mut going = true;
    let mut nu = 0;
    while going && nu < LIMIT {
        match try_nonce(key, &whole, &mu, nu) {
            Outcome::Fails => {}
            Outcome::Signs(sig, a) => {
                result = Some((sig, nu, a));
                going = false;
            }
            Outcome::Broken => going = false,
        }
        nu += 1;
    }
    result
}

/// The rounding g of nonce nu of a formatted message, in the clear. None if place j + 1 mod 4 lacks piece j.
pub fn rounding_in_clear(keys: &[Keys; 4], formatted: &[u8], nu: u32) -> Option<Vec<u8>> {
    let whole = gather(keys)?;
    let mu = sign::mu(&keys[0].tr(), formatted);
    Some(nonce(&keys[0], &whole, &mu, nu).g.clone())
}

/// Whether attempt a of nonce nu passes (T1) and (T2), and whether its nonce then passes (T3) on it, in the clear.
/// None if some place j + 1 mod 4 lacks piece j.
pub fn verdict_in_clear(keys: &[Keys; 4], formatted: &[u8], nu: u32, a: u32) -> Option<(bool, bool)> {
    let whole = gather(keys)?;
    let key = &keys[0];
    let mu = sign::mu(&key.tr(), formatted);
    let n = nonce(key, &whole, &mu, nu);
    let at = attempt(key, &whole, &mu, &n, nu, a);
    if at.low != Low::Pass {
        return Some((false, false));
    }
    let passes = matches!(finish(key, &n, &at, a), Outcome::Signs(_, _));
    Some((true, passes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::generate;
    use crate::params::Q;
    use crate::params::{BETA, GAMMA1, GAMMA2, K, L, OMEGA, PK_LEN, SIG_LEN};
    use crate::pieces::times_a;
    use mldsa::encode::{SecretParts, sig_encode, sk_decode};
    use mldsa::hash::commitment_hash;
    use mldsa::ring::{centre, from_signed, multiply, size};
    use mldsa::round::{high_bits, low_bits, make_hint};
    use mldsa::{Hint, MAX_K, MAX_L, PublicKey, Set};

    const SEED: [u8; 32] = [11; 32];

    /// The four parties' keys, and the parts of the stock secret key that they share.
    fn dealt() -> ([Keys; 4], SecretParts) {
        let (_, encoded) = generate(&SEED).unwrap();
        let mut pk = vec![0; PK_LEN];
        let mut sk = vec![0; Set::MlDsa65.sk_len()];
        let stock = crate::oracle::derive(&SEED, b"stock-key", &[]);
        assert!(mldsa::keygen(Set::MlDsa65, &stock, &mut pk, &mut sk));
        let keys = [
            Keys::decode(&encoded[0]).unwrap(),
            Keys::decode(&encoded[1]).unwrap(),
            Keys::decode(&encoded[2]).unwrap(),
            Keys::decode(&encoded[3]).unwrap(),
        ];
        (keys, sk_decode(Set::MlDsa65, &sk))
    }

    /// y = sum_j (Y_j - m_j) - 2 G g - G mod q, the nonce of Lemma 2.
    fn combined(n: &NonceSum, at: &Attempt) -> Vec<u32> {
        let mut y = vec![0; NONCE_LEN];
        for i in 0..NONCE_LEN {
            for j in 0..PARTIES {
                y[i] = add(y[i], sub(n.pieces[j].y[i], from_signed(at.masks[j].mask[i])));
            }
            y[i] = sub(sub(y[i], mul(2 * crate::params::G, n.g[i] as u32)), crate::params::G);
        }
        y
    }

    /// The polynomial r of a vector.
    fn poly(v: &[u32], r: usize) -> [u32; 256] {
        let mut p = [0; 256];
        p.copy_from_slice(&v[256 * r..256 * r + 256]);
        p
    }

    /// One pass of FIPS 204's signing loop (Algorithm 7, lines 11 to 30) on the nonce y, written from the standard
    /// with the stock key's s1, s2 and t0: its w1, and its signature unless a test refuses the attempt.
    fn stock_attempt(
        public: &PublicKey,
        parts: &SecretParts,
        mu: &[u8; 64],
        y: &[u32],
    ) -> (Vec<u8>, Option<Vec<u8>>) {
        let w = times_a(&public.a, y);
        let mut w1 = [[0; 256]; MAX_K];
        for r in 0..K {
            w1[r] = high_bits(Set::MlDsa65, &poly(&w, r));
        }
        let c_tilde = commitment_hash(Set::MlDsa65, mu, &w1)[..48].to_vec();
        let c = mldsa::sample::challenge(Set::MlDsa65, &c_tilde);
        let mut z = [[0; 256]; MAX_L];
        let mut fits = true;
        for r in 0..L {
            let cs1 = multiply(&c, &parts.s1[r]);
            for j in 0..256 {
                z[r][j] = add(y[256 * r + j], cs1[j]);
                fits &= size(centre(z[r][j])) < GAMMA1 as u32 - BETA;
            }
        }
        let mut h: [Hint; MAX_K] = [[false; 256]; MAX_K];
        let mut ones = 0;
        for r in 0..K {
            let (cs2, ct0) = (multiply(&c, &parts.s2[r]), multiply(&c, &parts.t0[r]));
            let mut v = [0; 256];
            for j in 0..256 {
                v[j] = sub(w[256 * r + j], cs2[j]);
            }
            let r0 = low_bits(Set::MlDsa65, &v);
            for j in 0..256 {
                fits &= size(r0[j]) < GAMMA2 as u32 - BETA && size(centre(ct0[j])) < GAMMA2 as u32;
                h[r][j] = make_hint(Set::MlDsa65, sub(0, ct0[j]), add(v[j], ct0[j]));
                ones += h[r][j] as usize;
            }
        }
        let mut out = vec![0; COMMIT_LEN];
        for i in 0..COMMIT_LEN {
            out[i] = w1[i / 256][i % 256] as u8;
        }
        let mut sig = vec![0; SIG_LEN];
        if fits && ones <= OMEGA && sig_encode(Set::MlDsa65, &c_tilde, &z, &h, &mut sig) {
            (out, Some(sig))
        } else {
            (out, None)
        }
    }

    #[test]
    fn accepted_attempts_are_stock_attempts_on_the_combined_nonce() {
        // Lemma 2 of proofs/stateless-four.md. Where (T1) passes, w1 is the stock HighBits(A y). Where (T1) to (T3)
        // pass, the stock attempt on y passes too, with the same c tilde, z and hint, so the same bytes.
        let (keys, parts) = dealt();
        let whole = gather(&keys).unwrap();
        let key = &keys[0];
        let (mut windows, mut accepted) = (0, 0);
        for m in 0..8u8 {
            let mu = sign::mu(&key.tr(), &[0, 0, m]);
            for nu in 0..3 {
                let n = nonce(key, &whole, &mu, nu);
                for a in 0..10 {
                    let at = attempt(key, &whole, &mu, &n, nu, a);
                    let (w1, stock) = stock_attempt(&key.public, &parts, &mu, &combined(&n, &at));
                    if let Low::Window(_) = at.low {
                        continue;
                    }
                    windows += 1;
                    assert_eq!(w1, at.w1, "message {m}, nonce {nu}, attempt {a}");
                    let outcome = if at.low == Low::Pass { finish(key, &n, &at, a) } else { Outcome::Fails };
                    assert!(!matches!(outcome, Outcome::Broken), "message {m}, nonce {nu}, attempt {a}");
                    if let Outcome::Signs(sig, _) = outcome {
                        accepted += 1;
                        assert_eq!(Some(sig), stock, "message {m}, nonce {nu}, attempt {a}");
                    }
                }
            }
        }
        assert!(windows >= 20 && accepted >= 5, "{windows} attempts in the window, {accepted} accepted");
    }

    /// N = sum X - q h mod k q, as the representative in [-k q / 2, k q / 2).
    fn remainder(x: &[u64], h: u8, k: u64) -> i64 {
        let modulus = k * Q as u64;
        let mut sum = 0;
        for j in 0..x.len() {
            sum += x[j];
        }
        let n = (sum + modulus - (h as u64 * Q as u64) % modulus) % modulus;
        if n >= modulus / 2 { n as i64 - modulus as i64 } else { n as i64 }
    }

    /// The least and the greatest X with I_b(X) = i: from ceil(i q / 2^b) to ceil((i + 1) q / 2^b) - 1.
    fn cell(i: u64, b: u32) -> (u64, u64) {
        (least(i, b), least(i + 1, b) - 1)
    }

    /// ceil(i q / 2^b).
    fn least(i: u64, b: u32) -> u64 {
        (i * Q as u64 + (1 << b) - 1) >> b
    }

    #[test]
    fn roundings_leave_the_remainders_of_lemma_1() {
        // Lemma 1: N = sum X - q h mod k q lies in [a0, a0 + q) with a0 in [-63, 128] for the nonce and in [-511, 512]
        // for w. Known summands sit at the top or the bottom of their cells, and the hidden one crosses each
        // multiple of q near which the rounding turns.
        let q = Q as u64;
        for (b, k, parts, low, high) in [(17u32, 8u64, 4usize, -63i64, 128i64), (15, 16, 5, -511, 512)] {
            let (mut least, mut most) = (i64::MAX, i64::MIN);
            for top in [false, true] {
                for start in [3u64, 1000, 77_777] {
                    let mut x = vec![0u64; parts];
                    for j in 0..parts - 1 {
                        let (bottom, upper) = cell((start * (j as u64 + 5)) % (k << b), b);
                        x[j] = if top { upper } else { bottom };
                    }
                    let mut known = 0;
                    for j in 0..parts - 1 {
                        known += x[j];
                    }
                    for m in 1..(parts as u64 * k) {
                        let aim = (m * q + k * q - known % (k * q)) % (k * q);
                        for d in 0..1400u64 {
                            x[parts - 1] = (aim + k * q + d - 700) % (k * q);
                            let h = if parts == 4 {
                                nonce_rounding(&[x[0], x[1], x[2], x[3]])
                            } else {
                                commit_rounding(&[x[0], x[1], x[2], x[3], x[4]])
                            };
                            let n = remainder(&x, h, k);
                            least = least.min(n);
                            most = most.max(n);
                            assert!(
                                low <= n && n < high + q as i64,
                                "b {b}: N {n} against [{low}, {high} + q)"
                            );
                        }
                    }
                }
            }
            // The bounds are met at both ends, so a wrong constant in a rounding shows.
            assert!(least <= low + 2 && most >= high + q as i64 - 3, "b {b}: {least} to {most} - q");
        }
    }

    #[test]
    fn the_low_part_that_t2_bounds_is_the_stock_one() {
        // Where (T1) passes, Y = psi' + w1 - 8 G satisfies (Y - U') / 16 - M' = w - c s2 - 2 gamma2 w1 mod q, with Y -
        // U' a multiple of 16, for U' and M' the sums of the four u'_j and m'_j and w = A y.
        let (keys, parts) = dealt();
        let whole = gather(&keys).unwrap();
        let key = &keys[0];
        let mut checked = 0;
        for m in 0..4u8 {
            let mu = sign::mu(&key.tr(), &[0, 0, m]);
            let n = nonce(key, &whole, &mu, 0);
            for a in 0..12 {
                let at = attempt(key, &whole, &mu, &n, 0, a);
                if let Low::Window(_) = at.low {
                    continue;
                }
                checked += 1;
                let w = times_a(&key.public.a, &combined(&n, &at));
                for i in 0..COMMIT_LEN {
                    let (mut u, mut m2) = (0i64, 0i64);
                    for j in 0..PARTIES {
                        u += at.masks[j].dither2[i] as i64;
                        m2 += at.masks[j].mask2[i] as i64;
                    }
                    let y = at.psi2[i] as i64 + at.w1[i] as i64 - 8 * crate::params::G as i64;
                    assert_eq!((y - u).rem_euclid(16), 0, "attempt {a}, place {i}");
                    let r = from_signed(((y - u) / 16 - m2) as i32);
                    let cs2 = multiply(&at.c, &parts.s2[i / 256])[i % 256];
                    assert_eq!(
                        r,
                        sub(sub(w[i], cs2), mul(2 * GAMMA2 as u32, at.w1[i] as u32)),
                        "attempt {a}, place {i}"
                    );
                }
            }
        }
        assert!(checked >= 5, "{checked}");
    }

    #[test]
    fn a_nonce_whose_first_passing_attempt_fails_t3_fails() {
        let (keys, _) = dealt();
        let whole = gather(&keys).unwrap();
        let key = &keys[0];
        let mut failed = 0;
        for m in 0..6u8 {
            let mu = sign::mu(&key.tr(), &[0, 0, m]);
            for nu in 0..3 {
                let n = nonce(key, &whole, &mu, nu);
                let mut a = 0;
                while attempt(key, &whole, &mu, &n, nu, a).low != Low::Pass {
                    a += 1;
                    assert!(a < 4096, "message {m}, nonce {nu}: no attempt passes");
                }
                let at = attempt(key, &whole, &mu, &n, nu, a);
                let mut psi = vec![0; NONCE_LEN];
                for i in 0..NONCE_LEN {
                    psi[i] = add(n.xi[i], mul(8, at.cs1[i]));
                }
                let fails = sign::high_test(&psi).is_some();
                failed += fails as usize;
                assert_eq!(
                    matches!(try_nonce(key, &whole, &mu, nu), Outcome::Fails),
                    fails,
                    "message {m}, nonce {nu}"
                );
            }
        }
        assert!(failed >= 2, "{failed}");
    }

    #[test]
    fn the_first_nonce_that_does_not_fail_signs_and_lower_ones_fail() {
        let (keys, _) = dealt();
        let whole = gather(&keys).unwrap();
        let key = &keys[0];
        let formatted = [0, 0, 1, 2, 3];
        let (sig, nu, a) = sign_in_clear(&keys, &formatted).unwrap();
        let mu = sign::mu(&key.tr(), &formatted);
        for lower in 0..nu {
            assert!(matches!(try_nonce(key, &whole, &mu, lower), Outcome::Fails));
        }
        let n = nonce(key, &whole, &mu, nu);
        for b in 0..a {
            assert_ne!(attempt(key, &whole, &mu, &n, nu, b).low, Low::Pass);
        }
        assert!(matches!(try_nonce(key, &whole, &mu, nu), Outcome::Signs(s, b) if s == sig && b == a));
        assert!(key.public.verify_mu(&mu, &sig));
    }
}
