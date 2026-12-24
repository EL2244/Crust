//! The arithmetic of signing (specification, section 5.3): mu and the challenge, the products c s and c t0, the
//! tests (T1) to (T3), the response z, and the assembly of a signature.
//!
//! The inputs are values of the whole key, or sums over all four pieces, which a party forms only where the protocol
//! lets it. Where a value may still be secret (a piece, or psi before the protocol opens it), a function has no
//! branch, index or division on it, and opens only its verdict: the first failing polynomial, which the protocol
//! then shows, or whether a division is exact.
use crate::params::{
    BETA, COMMIT_LEN, G, GAMMA1, GAMMA2, HINT_DOWN, HINT_UP, K, L, NONCE_LEN, OMEGA, PARTIES, SIG_LEN,
    T1_END, T1_LOW, T3_END, T3_LOW,
};
use mldsa::encode::sig_encode;
use mldsa::hash::{commitment_hash, mu_internal};
use mldsa::ring::{centre, from_signed, multiply_out, ntt, size};
use mldsa::round::{differences, high_bits, use_hints};
use mldsa::{Hint, MAX_K, MAX_L, Poly, PublicKey, Set};
use zeroize::Zeroize;

/// Bytes of the commitment hash c tilde of ML-DSA-65.
pub const C_TILDE_LEN: usize = 48;

/// mu = H(tr, M') for the formatted message M' of FIPS 204.
pub fn mu(tr: &[u8; 64], formatted: &[u8]) -> [u8; 64] {
    mu_internal(tr, formatted)
}

/// The commitment hash c tilde of mu and w1 (48 bytes), and its challenge c. w1 holds 1536 values below 16.
pub fn challenge(mu: &[u8; 64], w1: &[u8]) -> (Vec<u8>, Poly) {
    let hash = commitment_hash(Set::MlDsa65, mu, &rows(w1));
    let c_tilde = hash[..C_TILDE_LEN].to_vec();
    let c = mldsa::sample::challenge(Set::MlDsa65, &c_tilde);
    (c_tilde, c)
}

/// c s1 as 1280 values and c s2 as 1536 values, mod q, for a piece s of 2816 values. The transform has no branch on
/// s.
pub fn times_c(c: &Poly, piece: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let c_hat = transform(c);
    (product(&c_hat, piece, 0, L), product(&c_hat, piece, NONCE_LEN, K))
}

/// c t0 over the integers, for the 1536 centred values of t0. Each value is at most 49 times 2^12 in size, far inside
/// (-q/2, q/2), so the centred product mod q is exact.
pub fn ct0(c: &Poly, t0: &[i32]) -> Vec<i32> {
    let mut lifted = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        lifted[i] = from_signed(t0[i]);
    }
    let p = product(&transform(c), &lifted, 0, K);
    let mut out = vec![0; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        out[i] = centre(p[i]);
    }
    out
}

/// The verdict of (T1) and (T2) on an attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Low {
    /// Both pass.
    Pass,
    /// (T1) fails, and this is the first polynomial of psi' (0 to 5) on which it fails.
    Window(usize),
    /// (T1) passes, and more than omega coefficients could take a hint.
    Hints,
}

/// (T1) on each polynomial of psi' in order, and then (T2) with Y = psi' + w1 - 8 G: at most 55 coefficients with
/// floor((Y + 576) / 16) + c t0 > gamma2 or ceil((Y - 572) / 16) + c t0 <= -gamma2. psi' holds 1536 values below q,
/// w1 1536 values below 16, and ct0 the 1536 values of c t0. Only the verdict is opened, and (T2) runs only if (T1)
/// passes.
pub fn low_test(psi2: &[u32], w1: &[u8], ct0: &[i32]) -> Low {
    let first = ct::open(first_outside(psi2, K, T1_LOW, T1_END)) as usize;
    if first < K {
        Low::Window(first)
    } else if ct::open(1 ^ below(hints(psi2, w1, ct0), OMEGA as u32 + 1)) == 1 {
        Low::Hints
    } else {
        Low::Pass
    }
}

/// Whether (T1) fails on the 256 values of one polynomial of psi'.
pub fn window_fails(psi2_poly: &[u32]) -> bool {
    ct::open(first_outside(psi2_poly, 1, T1_LOW, T1_END)) == 0
}

/// (T3) on each polynomial of psi (1280 values below q) in order: the first on which it fails, or None.
pub fn high_test(psi: &[u32]) -> Option<usize> {
    let first = ct::open(first_outside(psi, L, T3_LOW, T3_END)) as usize;
    if first < L { Some(first) } else { None }
}

/// z = (psi + g - sum of the four dithers u_j) / 8 - G - sum of the four masks m_j over the integers, or None unless
/// every division is exact or if a length is wrong. psi and the rounding g hold 1280 values; dithers and masks hold
/// the four pieces, piece j at places 1280 j to 1280 j + 1279. z is then public, as step 9 opens it.
pub fn response(psi: &[u32], g: &[u8], dithers: &[u32], masks: &[i32]) -> Option<Vec<i32>> {
    let four = PARTIES * NONCE_LEN;
    if psi.len() != NONCE_LEN || g.len() != NONCE_LEN || dithers.len() != four || masks.len() != four {
        return None;
    }
    let mut z = vec![0; NONCE_LEN];
    let mut rest = 0;
    for i in 0..NONCE_LEN {
        let mut u = 0u32;
        let mut m = 0i32;
        for j in 0..PARTIES {
            u = u.wrapping_add(dithers[NONCE_LEN * j + i]);
            m = m.wrapping_add(masks[NONCE_LEN * j + i]);
        }
        let t = (psi[i] as i32).wrapping_add(g[i] as i32).wrapping_sub(u as i32);
        rest |= t & 7;
        z[i] = (t >> 3).wrapping_sub(G as i32).wrapping_sub(m);
    }
    if ct::open(rest != 0) {
        z.zeroize();
        return None;
    }
    ct::open_slice(&z);
    Some(z)
}

/// The signature (c tilde, z, h) of FIPS 204, with h set where HighBits(A z - c t1 2^13) differs from w1. None if a
/// length is wrong, if some |z| reaches gamma1 - beta, if h has more than 55 ones, or if UseHint with h does not lead
/// the verifier to w1. Else the 3309 bytes, which verify on mu if c tilde is the commitment hash of mu and w1. All
/// inputs are public.
pub fn signature(public: &PublicKey, c_tilde: &[u8], c: &Poly, z: &[i32], w1: &[u8]) -> Option<Vec<u8>> {
    if c_tilde.len() != C_TILDE_LEN || z.len() != NONCE_LEN || w1.len() != COMMIT_LEN || !short(z) {
        return None;
    }
    let mut response = [[0; 256]; MAX_L];
    for i in 0..NONCE_LEN {
        response[i / 256][i % 256] = from_signed(z[i]);
    }
    let mut w = [[0; 256]; MAX_K];
    public.estimate_for(c, &response, &mut w);
    let target = rows(w1);
    let mut h: [Hint; MAX_K] = [[false; 256]; MAX_K];
    let mut reached = true;
    for r in 0..K {
        h[r] = differences(&high_bits(Set::MlDsa65, &w[r]), &target[r]);
        if use_hints(Set::MlDsa65, &h[r], &w[r]) != target[r] {
            reached = false;
        }
    }
    let mut sig = vec![0; SIG_LEN];
    // sigEncode refuses a hint with more than omega ones.
    if reached && sig_encode(Set::MlDsa65, c_tilde, &response, &h, &mut sig) { Some(sig) } else { None }
}

/// Whether each |z| is below gamma1 - beta.
fn short(z: &[i32]) -> bool {
    let mut fits = true;
    for i in 0..z.len() {
        if size(z[i]) >= GAMMA1 as u32 - BETA {
            fits = false;
        }
    }
    fits
}

/// The k polynomials of 1536 values below 16.
fn rows(w1: &[u8]) -> [Poly; MAX_K] {
    let mut out = [[0; 256]; MAX_K];
    for i in 0..COMMIT_LEN {
        out[i / 256][i % 256] = w1[i] as u32;
    }
    out
}

/// The transform of c.
fn transform(c: &Poly) -> Poly {
    let mut c_hat = *c;
    ntt(&mut c_hat);
    c_hat
}

/// c times each of count polynomials of v from place from, mod q, for c given by its transform.
fn product(c_hat: &Poly, v: &[u32], from: usize, count: usize) -> Vec<u32> {
    let mut out = vec![0; 256 * count];
    for p in 0..count {
        let mut part = [0; 256];
        for j in 0..256 {
            part[j] = v[from + 256 * p + j];
        }
        ntt(&mut part);
        let mut cs = multiply_out(c_hat, &part);
        for j in 0..256 {
            out[256 * p + j] = cs[j];
        }
        part.zeroize();
        cs.zeroize();
    }
    out
}

/// The first of count polynomials of v with a value outside [low, end), or count if none, with no branch on v.
fn first_outside(v: &[u32], count: usize, low: u32, end: u32) -> u32 {
    let mut first = count as u32;
    for k in 0..count {
        let p = count - 1 - k;
        let mut outside = 0;
        for j in 0..256 {
            let x = v[256 * p + j];
            outside |= below(x, low) | (1 ^ below(x, end));
        }
        let pick = 0u32.wrapping_sub(outside);
        first = (p as u32 & pick) | (first & !pick);
    }
    first
}

/// The coefficients that could take a hint (T2), with no branch on psi'.
fn hints(psi2: &[u32], w1: &[u8], ct0: &[i32]) -> u32 {
    let mut count = 0;
    for i in 0..COMMIT_LEN {
        let y = (psi2[i] as i32).wrapping_add(w1[i] as i32).wrapping_sub(8 * G as i32);
        let up = ((y + HINT_UP as i32) >> 4) + ct0[i];
        let down = -((HINT_DOWN as i32 - y) >> 4) + ct0[i];
        count += above(up, GAMMA2) | (1 ^ above(down, -GAMMA2));
    }
    count
}

/// 1 if a < b, and else 0, for numbers below 2^31.
fn below(a: u32, b: u32) -> u32 {
    a.wrapping_sub(b) >> 31
}

/// 1 if a > b, and else 0, for numbers of size below 2^30.
fn above(a: i32, b: i32) -> u32 {
    (b.wrapping_sub(a) as u32) >> 31
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{PK_LEN, Q};
    use mldsa::encode::sig_decode;
    use mldsa::ring::{challenge_times, multiply};

    fn stream_values(label: &[u8], n: usize, bound: u32) -> Vec<u32> {
        let mut v = vec![0; n];
        let mut s = mldsa::Xof::labelled(b"nunatak-stateless/test-sign").with(label).finish();
        for i in 0..n {
            v[i] = nunatak::draw::below(&mut s, bound, (bound.next_power_of_two() - 1).max(255));
        }
        v
    }

    #[test]
    fn the_window_of_t1_and_the_count_of_t2_have_their_edges() {
        let mut psi2 = vec![Q / 2; COMMIT_LEN];
        let w1 = vec![8; COMMIT_LEN];
        let zero = vec![0; COMMIT_LEN];
        assert_eq!(low_test(&psi2, &w1, &zero), Low::Pass);
        for (value, want) in [(T1_LOW, Low::Pass), (T1_LOW - 1, Low::Window(3)), (T1_END - 1, Low::Pass)] {
            psi2[3 * 256 + 17] = value;
            assert_eq!(low_test(&psi2, &w1, &zero), want, "value {value}");
            assert_eq!(window_fails(&psi2[768..1024]), want != Low::Pass);
        }
        psi2[3 * 256 + 17] = T1_END;
        assert_eq!(low_test(&psi2, &w1, &zero), Low::Window(3));
        psi2[5 * 256] = 0;
        psi2[256 + 255] = Q - 1;
        assert_eq!(low_test(&psi2, &w1, &zero), Low::Window(1));
        // With psi' = (q - 1) / 2 and w1 = 8, Y = 8: r+ = 36 + c t0 and r- = -35 + c t0.
        let psi2 = vec![Q / 2; COMMIT_LEN];
        for (ct, hints) in
            [(GAMMA2 - 36, false), (GAMMA2 - 35, true), (35 - GAMMA2, true), (36 - GAMMA2, false)]
        {
            let mut near = vec![0; COMMIT_LEN];
            for i in 0..56 {
                near[7 * i] = ct;
            }
            assert_eq!(low_test(&psi2, &w1, &near), if hints { Low::Hints } else { Low::Pass }, "c t0 {ct}");
            near[0] = 0;
            assert_eq!(low_test(&psi2, &w1, &near), Low::Pass, "55 at c t0 {ct}");
        }
    }

    #[test]
    fn r_plus_and_r_minus_bound_r_for_every_dither_and_mask() {
        // r = (Y - U') / 16 - m' for U' in [0, 60] (four dithers below 16) and m' in [-36, 32] (four masks in
        // [-9, 8]), whenever Y - U' is a multiple of 16. The bounds are tight at both ends.
        let (up_low, down_high) = (HINT_UP as i32, HINT_DOWN as i32);
        for y in -2000i32..2000 {
            let up = (y + up_low) >> 4;
            let down = -((down_high - y) >> 4);
            let (mut least, mut most) = (i32::MAX, i32::MIN);
            for u in 0..=60 {
                if (y - u).rem_euclid(16) != 0 {
                    continue;
                }
                for m in -36..=32 {
                    let r = (y - u) / 16 - m;
                    assert!(down <= r && r <= up, "Y {y}, U' {u}, m' {m}");
                    least = least.min(r);
                    most = most.max(r);
                }
            }
            assert_eq!((least, most), (down, up), "Y {y}");
        }
    }

    #[test]
    fn the_window_of_t3_has_its_edges() {
        let mut psi = vec![Q / 2; NONCE_LEN];
        assert_eq!(high_test(&psi), None);
        for (value, want) in [(T3_LOW, None), (T3_LOW - 1, Some(4)), (T3_END - 1, None), (T3_END, Some(4))] {
            psi[4 * 256 + 200] = value;
            assert_eq!(high_test(&psi), want, "value {value}");
        }
        psi[2 * 256] = 0;
        assert_eq!(high_test(&psi), Some(2));
    }

    #[test]
    fn the_response_divides_exactly_or_refuses() {
        let g = vec![3u8; NONCE_LEN];
        let mut dithers = vec![1u32; PARTIES * NONCE_LEN];
        dithers[5] = 0;
        let masks = vec![-2i32; PARTIES * NONCE_LEN];
        let mut psi = vec![8 * 1000 + 1; NONCE_LEN];
        psi[5] = 8 * 1000;
        let z = response(&psi, &g, &dithers, &masks).unwrap();
        assert_eq!(z[0], 1000 - G as i32 + 8);
        assert_eq!(z[5], 1000 - G as i32 + 8);
        psi[9] += 1;
        assert_eq!(response(&psi, &g, &dithers, &masks), None);
        psi[9] -= 1;
        assert_eq!(response(&psi[1..], &g, &dithers, &masks), None);
        assert_eq!(response(&psi, &g, &dithers[1..], &masks), None);
    }

    #[test]
    fn products_match_the_schoolbook_and_the_challenge_is_stock() {
        let c = mldsa::sample::sample_in_ball(b"c", 49);
        let piece = stream_values(b"piece", NONCE_LEN + COMMIT_LEN, Q);
        let (cs1, cs2) = times_c(&c, &piece);
        for p in 0..L + K {
            let mut s = [0; 256];
            s.copy_from_slice(&piece[256 * p..256 * p + 256]);
            let want = multiply(&c, &s);
            let got =
                if p < L { &cs1[256 * p..256 * p + 256] } else { &cs2[256 * (p - L)..256 * (p - L) + 256] };
            assert_eq!(got, &want[..], "polynomial {p}");
        }
        let t0 = stream_values(b"t0", COMMIT_LEN, 8192);
        let mut low = vec![0; COMMIT_LEN];
        for i in 0..COMMIT_LEN {
            low[i] = 4096 - t0[i] as i32;
        }
        let product = ct0(&c, &low);
        for r in 0..K {
            let mut t = [0; 256];
            t.copy_from_slice(&low[256 * r..256 * r + 256]);
            assert_eq!(&product[256 * r..256 * r + 256], &challenge_times(&c, &t)[..]);
        }
        let w1 = stream_values(b"w1", COMMIT_LEN, 16);
        let mut small = vec![0u8; COMMIT_LEN];
        for i in 0..COMMIT_LEN {
            small[i] = w1[i] as u8;
        }
        let (c_tilde, c) = challenge(&[4; 64], &small);
        assert_eq!(c_tilde.len(), 48);
        assert_eq!(&commitment_hash(Set::MlDsa65, &[4; 64], &rows(&small))[..48], &c_tilde[..]);
        assert_eq!(c, mldsa::sample::challenge(Set::MlDsa65, &c_tilde));
        let formatted = [&[0u8, 3][..], b"ctx", b"message"].concat();
        assert_eq!(mu(&[6; 64], &formatted), mldsa::hash::mu(&[6; 64], b"ctx", b"message").unwrap());
    }

    /// A stock signature, decoded: the key, c tilde, c, z and the w1 that the verifier reaches.
    fn stock() -> (PublicKey, Vec<u8>, Vec<u8>, Poly, Vec<i32>, Vec<u8>) {
        let mut pk = vec![0; PK_LEN];
        let mut sk = vec![0; Set::MlDsa65.sk_len()];
        assert!(mldsa::keygen(Set::MlDsa65, &[8; 32], &mut pk, &mut sk));
        let mut sig = vec![0; SIG_LEN];
        assert!(mldsa::sign(Set::MlDsa65, &sk, b"", b"stock", &[1; 32], &mut sig));
        let public = PublicKey::expand(Set::MlDsa65, &pk).unwrap();
        let (mut z, mut h) = ([[0; 256]; MAX_L], [[false; 256]; MAX_K]);
        assert!(sig_decode(Set::MlDsa65, &sig, &mut z, &mut h));
        let c = mldsa::sample::challenge(Set::MlDsa65, &sig[..48]);
        let mut w1 = [[0; 256]; MAX_K];
        public.recompute_for(&c, &z, &h, &mut w1);
        let (mut zs, mut w1s) = (vec![0; NONCE_LEN], vec![0; COMMIT_LEN]);
        for i in 0..NONCE_LEN {
            zs[i] = centre(z[i / 256][i % 256]);
        }
        for i in 0..COMMIT_LEN {
            w1s[i] = w1[i / 256][i % 256] as u8;
        }
        (public, sig[..48].to_vec(), sig, c, zs, w1s)
    }

    /// HighBits(A z - c t1 2^13), which z reaches with a hint of no ones.
    fn reached_with_no_hint(public: &PublicKey, c: &Poly, z: &[i32]) -> Vec<u8> {
        let mut response = [[0; 256]; MAX_L];
        for i in 0..NONCE_LEN {
            response[i / 256][i % 256] = from_signed(z[i]);
        }
        let mut w = [[0; 256]; MAX_K];
        public.estimate_for(c, &response, &mut w);
        let mut out = vec![0; COMMIT_LEN];
        for r in 0..K {
            let high = high_bits(Set::MlDsa65, &w[r]);
            for j in 0..256 {
                out[256 * r + j] = high[j] as u8;
            }
        }
        out
    }

    #[test]
    fn a_signature_is_assembled_as_the_stock_signer_made_it() {
        let (public, c_tilde, sig, c, z, w1) = stock();
        assert_eq!(signature(&public, &c_tilde, &c, &z, &w1), Some(sig));
        // The norm of z, at the edge, with the w1 that this z reaches with no hint.
        let mut long = z.clone();
        for (value, fits) in
            [(GAMMA1 - BETA as i32 - 1, true), (GAMMA1 - BETA as i32, false), (BETA as i32 - GAMMA1, false)]
        {
            long[700] = value;
            let reached = reached_with_no_hint(&public, &c, &long);
            assert_eq!(signature(&public, &c_tilde, &c, &long, &reached).is_some(), fits, "z {value}");
        }
        // A w1 two cells away is out of reach of a hint; a w1 one cell away at 56 places needs too many ones.
        let mut far = w1.clone();
        far[99] = ((far[99] as u32 + 2) % 16) as u8;
        assert_eq!(signature(&public, &c_tilde, &c, &z, &far), None);
        let mut many = w1.clone();
        let mut moved = 0;
        let mut w = [[0; 256]; MAX_K];
        let mut response = [[0; 256]; MAX_L];
        for i in 0..NONCE_LEN {
            response[i / 256][i % 256] = from_signed(z[i]);
        }
        public.estimate_for(&c, &response, &mut w);
        for i in 0..COMMIT_LEN {
            // Move w1 to the cell that a hint names, where it does not already differ.
            let (r, j) = (i / 256, i % 256);
            let named = mldsa::round::use_hint(Set::MlDsa65, true, w[r][j]) as u8;
            if moved < 56 && w1[i] == high_bits(Set::MlDsa65, &w[r])[j] as u8 && named != w1[i] {
                many[i] = named;
                moved += 1;
            }
        }
        assert_eq!(moved, 56);
        assert_eq!(signature(&public, &c_tilde, &c, &z, &many), None);
        assert_eq!(signature(&public, &c_tilde[1..], &c, &z, &w1), None);
        let mut wide = c_tilde.clone();
        wide.extend_from_slice(&[0; 16]);
        assert_eq!(signature(&public, &wide, &c, &z, &w1), None);
    }

    #[test]
    fn two_like_rests_of_a_response_do_not_cancel() {
        let mut psi = vec![0; NONCE_LEN];
        psi[..2].fill(1);
        assert!(response(&psi, &[0; NONCE_LEN], &[0; 4 * NONCE_LEN], &[0; 4 * NONCE_LEN]).is_none());
    }
}
