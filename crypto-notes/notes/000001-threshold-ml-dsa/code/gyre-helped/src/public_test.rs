//! The public test of an attempt after its message, and the signature that a passing attempt gives. Signers and the
//! coordinator run these on opened values alone.
//!
//! An attempt publishes D mod 1024 before its message and E, psi = xi + 8 c s1 and psi' = x - 16 c s2 after it, each
//! in [0, q). When Test passes, the stock signer, run on the nonce y = y0 - m, signs with the same commitment and
//! response (T1 to T4 of section 1 of the proof file). Test is the stricter: some attempts that the stock
//! signer would sign fail it.
use alloc::vec;
use alloc::vec::Vec;
use mldsa::ring::{Matrix, Poly, Q, from_signed, multiply, sub_assign};
use mldsa::round::{differences, high_bits, use_hints, weight};
use mldsa::{MAX_K, MAX_L, Set};

/// Coefficients of z and psi, and of w1, psi', D and E.
const N1: usize = 1280;
const N2: usize = 1536;
/// beta, gamma1, gamma2 and omega of ML-DSA-65.
const BETA: i64 = 196;
const GAMMA1: i64 = 524288;
const GAMMA2: i64 = 261888;
const OMEGA: u32 = 55;
/// floor(q / 16), which centres the nonce.
const Y0: i64 = 523776;
/// The largest low part that the stock signer accepts: |r| <= gamma2 - beta - 1.
const LOW: i64 = GAMMA2 - BETA - 1;
/// m' lies on [M2_LOW, M2_HIGH], so the low part r = v - m' lies on [v - M2_HIGH, v - M2_LOW].
const M2_LOW: i64 = -9;
const M2_HIGH: i64 = 8;

/// The high bits w1 = (-D - E) mod 16 from D mod 1024 and E, for as many coefficients as both hold.
pub fn w1_of(d_low: &[u32], e: &[u32]) -> Vec<u32> {
    let n = if d_low.len() < e.len() { d_low.len() } else { e.len() };
    let mut out = Vec::with_capacity(n);
    for j in 0..n {
        out.push((32 - d_low[j] % 16 - e[j] % 16) % 16);
    }
    out
}

/// The offset o = D + 1024 theta - q in [-511, 512], with theta = floor((q - D + 512) / 1024). As q = 1024 * 8184 + 1,
/// it depends on D mod 1024 alone.
pub fn offset(d_low: u32) -> i64 {
    if d_low > 513 { d_low as i64 - 1025 } else { d_low as i64 - 1 }
}

/// The four clauses of the test, for inputs of the right lengths and ranges.
pub(crate) fn clauses(d_low: &[u32], w1: &[u32], psi: &[u32], psi2: &[u32], ct0: &[i32]) -> [bool; 4] {
    let q = Q as i64;
    let mut t1 = true;
    let mut t2 = true;
    let mut hints = 0;
    for j in 0..N2 {
        let o = offset(d_low[j]);
        let p = psi2[j] as i64;
        // (T1) psi' + 16 c s2, the lift X of x, stays in [o, o + q) for any |c s2| <= beta.
        if p < o + 16 * BETA || p >= o + q - 16 * BETA {
            t1 = false;
        }
        // (T2) The low part r = v - m' has |r| <= gamma2 - beta - 1 for every m' that the mask allows.
        let v = (p + w1[j] as i64) / 16 - GAMMA2;
        if v - M2_HIGH < -LOW || v - M2_LOW > LOW {
            t2 = false;
        }
        // (T3) A hint may be needed where r + c t0 can leave (-gamma2, gamma2].
        let t0 = ct0[j] as i64;
        if v - M2_LOW + t0 > GAMMA2 || v - M2_HIGH + t0 <= -GAMMA2 {
            hints += 1;
        }
    }
    // (T4) psi - 8 c s1, the nonce xi, stays in [0, q) for any |c s1| <= beta.
    let mut t4 = true;
    for i in 0..N1 {
        let p = psi[i] as i64;
        if p < 8 * BETA || p >= q - 8 * BETA {
            t4 = false;
        }
    }
    [t1, t2, hints <= OMEGA, t4]
}

/// Whether the inputs have the lengths and ranges of an honest attempt.
fn well_formed(d_low: &[u32], w1: &[u32], psi: &[u32], psi2: &[u32], ct0: &[i32]) -> bool {
    let mut good =
        d_low.len() == N2 && w1.len() == N2 && psi.len() == N1 && psi2.len() == N2 && ct0.len() == N2;
    if good {
        for j in 0..N2 {
            if d_low[j] >= 1024
                || w1[j] >= 16
                || psi2[j] >= Q
                || ct0[j] <= -(GAMMA2 as i32)
                || ct0[j] >= GAMMA2 as i32
            {
                good = false;
            }
        }
        for i in 0..N1 {
            if psi[i] >= Q {
                good = false;
            }
        }
    }
    good
}

/// The public test (T1 to T4) on D mod 1024, w1, psi, psi' and c t0 centred. Inputs of other lengths or ranges fail.
pub fn test(d_low: &[u32], w1: &[u32], psi: &[u32], psi2: &[u32], ct0: &[i32]) -> bool {
    if !well_formed(d_low, w1, psi, psi2, ct0) {
        return false;
    }
    let c = clauses(d_low, w1, psi, psi2, ct0);
    c[0] && c[1] && c[2] && c[3]
}

/// The response z = floor(psi / 8) - Y0 - m, with m given as field elements of [-292, 283], for as many
/// coefficients as both hold.
pub fn response(psi: &[u32], m: &[u32]) -> Vec<i32> {
    let n = if psi.len() < m.len() { psi.len() } else { m.len() };
    let mut z = Vec::with_capacity(n);
    for i in 0..n {
        let mask = mldsa::ring::centre(m[i] % Q) as i64;
        z.push((psi[i] as i64 / 8 - Y0 - mask) as i32);
    }
    z
}

/// The FIPS 204 signature (c_tilde, z, h) with the hint h that leads from A z - c t1 2^13 to w1, or None if z is out
/// of range, a hint cannot reach w1, more than 55 hints are needed, or a length is wrong.
pub fn signature(
    a: &Matrix,
    t1: &[Poly],
    c_tilde: &[u8],
    c: &Poly,
    z: &[i32],
    w1: &[u32],
) -> Option<Vec<u8>> {
    let set = Set::MlDsa65;
    let p = set.params();
    if a.k != p.k || a.l != p.l || t1.len() < p.k || z.len() != N1 || w1.len() != N2 || c_tilde.len() < p.hash
    {
        return None;
    }
    let mut zp = [[0u32; 256]; MAX_L];
    let mut in_range = true;
    for i in 0..N1 {
        let v = z[i] as i64;
        in_range = in_range && v > -(GAMMA1 - BETA) && v < GAMMA1 - BETA;
        zp[i / 256][i % 256] = from_signed(z[i]);
    }
    if !in_range {
        return None;
    }
    let mut w = [[0u32; 256]; MAX_K];
    a.times(&zp, &mut w);
    let mut h = [[false; 256]; MAX_K];
    let mut reached = true;
    for r in 0..p.k {
        let mut shifted = [0u32; 256];
        for j in 0..256 {
            shifted[j] = (t1[r][j] % 1024) << 13;
        }
        sub_assign(&mut w[r], &multiply(c, &shifted));
        let mut target = [0u32; 256];
        for j in 0..256 {
            target[j] = w1[256 * r + j];
        }
        h[r] = differences(&high_bits(set, &w[r]), &target);
        let hinted = use_hints(set, &h[r], &w[r]);
        for j in 0..256 {
            if hinted[j] != target[j] {
                reached = false;
            }
        }
    }
    let mut count = 0;
    for r in 0..p.k {
        count += weight(&h[r]);
    }
    if !reached || count > OMEGA {
        return None;
    }
    let mut sig = vec![0u8; set.sig_len()];
    if mldsa::encode::sig_encode(set, c_tilde, &zp, &h, &mut sig) { Some(sig) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::round::use_hint;

    const SET: Set = Set::MlDsa65;
    const G2: i32 = GAMMA2 as i32;
    const MESSAGE: &[u8] = b"a message";

    /// Inputs of the public test.
    struct Inputs {
        d_low: Vec<u32>,
        w1: Vec<u32>,
        psi: Vec<u32>,
        psi2: Vec<u32>,
        ct0: Vec<i32>,
    }

    /// The clauses and the verdict on values in the middle of their ranges, which pass with no hint, after a change.
    fn verdict(change: impl Fn(&mut Inputs)) -> ([bool; 4], bool) {
        let mut x = Inputs {
            d_low: vec![0; N2],
            w1: vec![0; N2],
            psi: vec![Q / 2; N1],
            psi2: vec![Q / 2; N2],
            ct0: vec![0; N2],
        };
        change(&mut x);
        (clauses(&x.d_low, &x.w1, &x.psi, &x.psi2, &x.ct0), test(&x.d_low, &x.w1, &x.psi, &x.psi2, &x.ct0))
    }

    const PASS: ([bool; 4], bool) = ([true; 4], true);

    /// The verdict when one coefficient has the given D mod 1024 and psi'.
    fn with_psi2(d_low: u32, psi2: u32) -> ([bool; 4], bool) {
        verdict(|x| {
            x.d_low[7] = d_low;
            x.psi2[7] = psi2;
        })
    }

    // T1 alone fails the test at each edge of its window, and one step inside passes. D mod 1024 = 513 gives the
    // offset 512 and the least psi' 512 + 16 * 196, and 514 gives -511 and the greatest -511 + q - 16 * 196 - 1.
    #[test]
    fn t1_alone_fails_the_test() {
        for (d_low, out, inside) in [(513, 3647, 3648), (514, 8376770, 8376769)] {
            assert_eq!(with_psi2(d_low, out), ([false, true, true, true], false));
            assert_eq!(with_psi2(d_low, inside), PASS);
        }
    }

    // T2 alone fails the test where floor(psi' / 16) leaves [205, 523570], with an offset that T1 admits there.
    #[test]
    fn t2_alone_fails_the_test() {
        for (d_low, out, inside) in [(514, 3279, 3280), (513, 8377136, 8377135)] {
            assert_eq!(with_psi2(d_low, out), ([true, false, true, true], false));
            assert_eq!(with_psi2(d_low, inside), PASS);
        }
    }

    // T3 alone fails the test at 56 places that may need a hint. 55 such places pass, and so do 56 places one step
    // short of needing one.
    #[test]
    fn t3_alone_fails_the_test() {
        let with = |n: usize, t0: i32| verdict(|x| x.ct0[..n].fill(t0));
        for (needs, short) in [(G2 - 8, G2 - 9), (8 - G2, 9 - G2)] {
            assert_eq!(with(56, needs), ([true, true, false, true], false));
            assert_eq!(with(55, needs), PASS);
            assert_eq!(with(56, short), PASS);
        }
    }

    // T4 alone fails the test where psi leaves [8 * 196, q - 8 * 196).
    #[test]
    fn t4_alone_fails_the_test() {
        for (out, inside) in [(1567, 1568), (8378849, 8378848)] {
            assert_eq!(verdict(|x| x.psi[7] = out), ([true, true, true, false], false));
            assert_eq!(verdict(|x| x.psi[7] = inside), PASS);
        }
    }

    // A value just out of its range fails the test though all four clauses hold, and the last value in range passes.
    #[test]
    fn values_out_of_range_fail_though_the_clauses_hold() {
        const REFUSED: ([bool; 4], bool) = ([true; 4], false);
        assert_eq!(verdict(|x| x.d_low[7] = 1024), REFUSED, "D mod 1024");
        assert_eq!(verdict(|x| x.d_low[7] = 1023), PASS);
        assert_eq!(verdict(|x| x.w1[7] = 16), REFUSED, "w1");
        assert_eq!(verdict(|x| x.w1[7] = 15), PASS);
        assert_eq!(verdict(|x| x.ct0[7] = -G2), REFUSED, "c t0 below");
        assert_eq!(verdict(|x| x.ct0[7] = 1 - G2), PASS);
        assert_eq!(verdict(|x| x.ct0[7] = G2), REFUSED, "c t0 above");
        assert_eq!(verdict(|x| x.ct0[7] = G2 - 1), PASS);
    }

    // An input that is one value too long fails the test though the clauses, which read its first values, hold.
    #[test]
    fn inputs_of_another_length_fail_though_the_clauses_hold() {
        const REFUSED: ([bool; 4], bool) = ([true; 4], false);
        assert_eq!(verdict(|x| x.d_low.push(0)), REFUSED, "D mod 1024");
        assert_eq!(verdict(|x| x.w1.push(0)), REFUSED, "w1");
        assert_eq!(verdict(|x| x.psi.push(Q / 2)), REFUSED, "psi");
        assert_eq!(verdict(|x| x.psi2.push(Q / 2)), REFUSED, "psi'");
        assert_eq!(verdict(|x| x.ct0.push(0)), REFUSED, "c t0");
        assert_eq!(verdict(|_| {}), PASS);
    }

    // psi' at q or above fails T2, and psi there fails T4, so no input reaches their two ranges alone.
    #[test]
    fn psi_and_psi2_at_q_or_above_fail_a_clause() {
        for p in [Q, Q + 1, u32::MAX] {
            assert!(!verdict(|x| x.psi2[7] = p).0[1]);
            assert!(!verdict(|x| x.psi[7] = p).0[3]);
        }
    }

    /// A public key with t1 = 0, under which A z alone fixes the high bits, so that any short z signs.
    struct Plain {
        a: Matrix,
        pk: Vec<u8>,
        mu: [u8; 64],
    }

    impl Plain {
        fn new() -> Plain {
            let rho = [7u8; 32];
            let mut pk = vec![0u8; SET.pk_len()];
            mldsa::encode::pk_encode(SET, &rho, &[[0; 256]; MAX_K], &mut pk);
            let mu = mldsa::hash::mu(&mldsa::hash::tr(&pk), b"", MESSAGE).unwrap();
            Plain { a: mldsa::sample::expand_a(SET, &rho), pk, mu }
        }

        /// z as ring elements, and A z.
        fn times(&self, z: &[i32]) -> ([Poly; MAX_L], [Poly; MAX_K]) {
            let mut zp = [[0u32; 256]; MAX_L];
            for i in 0..N1 {
                zp[i / 256][i % 256] = from_signed(z[i]);
            }
            let mut w = [[0u32; 256]; MAX_K];
            self.a.times(&zp, &mut w);
            (zp, w)
        }

        /// The high bits of A z.
        fn high(&self, z: &[i32]) -> Vec<u32> {
            let w = self.times(z).1;
            (0..N2).map(|j| use_hint(SET, false, w[j / 256][j % 256])).collect()
        }

        /// What signature gives on z and w1, and what the encoding alone gives on (c_tilde, z, h).
        fn sign(&self, z: &[i32], w1: &[u32]) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
            let (zp, w) = self.times(z);
            let mut rows = [[0u32; 256]; 6];
            let mut h = [[false; 256]; MAX_K];
            for r in 0..6 {
                rows[r].copy_from_slice(&w1[256 * r..256 * r + 256]);
                h[r] = differences(&high_bits(SET, &w[r]), &rows[r]);
            }
            let c_tilde = &mldsa::hash::commitment_hash(SET, &self.mu, &rows)[..48];
            let c = mldsa::sample::challenge(SET, c_tilde);
            let mut bare = vec![0u8; SET.sig_len()];
            let encoded = mldsa::encode::sig_encode(SET, c_tilde, &zp, &h, &mut bare);
            (signature(&self.a, &[[0; 256]; MAX_K], c_tilde, &c, z, w1), encoded.then_some(bare))
        }

        /// signature gives the encoded bytes, and the stock verifiers accept them.
        fn assert_signs(&self, z: &[i32], w1: &[u32]) {
            let (sig, bare) = self.sign(z, w1);
            assert_eq!(sig, bare);
            harness::stock::assert_verifies(&self.pk, b"", MESSAGE, &sig.unwrap());
        }

        /// signature gives nothing, and the stock verifiers refuse the bytes that it would have given.
        fn assert_refuses(&self, z: &[i32], w1: &[u32]) {
            let (sig, bare) = self.sign(z, w1);
            assert_eq!(sig, None);
            harness::stock::assert_refused(&self.pk, b"", MESSAGE, &bare.unwrap());
        }
    }

    /// A short z with its first value set.
    fn short_z(first: i32) -> Vec<i32> {
        let mut z: Vec<i32> = (0..N1 as i32).map(|i| i % 7 - 3).collect();
        z[0] = first;
        z
    }

    // A z of size gamma1 - beta = 524,092 gives no signature, and one step inside gives a valid one, at either sign.
    #[test]
    fn a_response_at_its_bound_gives_no_signature() {
        let key = Plain::new();
        for (out, inside) in [(524092, 524091), (-524092, -524091)] {
            let z = short_z(out);
            key.assert_refuses(&z, &key.high(&z));
            let z = short_z(inside);
            key.assert_signs(&z, &key.high(&z));
        }
    }

    // A hint moves the high bits one step, to the side that the low bits fix. A w1 one step to the other side, or two
    // steps away, needs one hint only and still gives no signature; the step that the hint makes gives a valid one.
    #[test]
    fn high_bits_that_no_hint_reaches_give_no_signature() {
        let key = Plain::new();
        let z = short_z(0);
        let high = key.high(&z);
        let hinted = use_hint(SET, true, key.times(&z).1[0][0]);
        let with = |first: u32| {
            let mut w1 = high.clone();
            w1[0] = first;
            w1
        };
        key.assert_refuses(&z, &with((2 * high[0] + 16 - hinted) % 16));
        key.assert_refuses(&z, &with((high[0] + 2) % 16));
        key.assert_signs(&z, &with(hinted));
        key.assert_signs(&z, &high);
    }

    // 55 hints give a valid signature, and 56 give none. The encoding refuses 56 as well, so no input reaches the
    // count in signature alone.
    #[test]
    fn at_most_55_hints_give_a_signature() {
        let key = Plain::new();
        let z = short_z(0);
        let w = key.times(&z).1;
        let with = |n: usize| {
            let mut w1 = key.high(&z);
            for j in 0..n {
                w1[j] = use_hint(SET, true, w[0][j]);
            }
            w1
        };
        key.assert_signs(&z, &with(55));
        assert_eq!(key.sign(&z, &with(56)), (None, None));
    }
}
