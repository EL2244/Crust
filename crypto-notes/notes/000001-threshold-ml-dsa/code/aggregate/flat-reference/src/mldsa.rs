//! The parts of FIPS 204 that the verifier runs itself, for ML-DSA-65, with the limits of flat 3 and 5 on their loops.
use crate::prime::{Q, pow_mod};
use crate::{field, words_of};
use shake::{ExtendableOutput, Shake128, Shake256, Update, XofReader};
use std::sync::LazyLock;

/// The bytes of a public key.
pub const KEY_BYTES: usize = 1952;
/// A polynomial, or its transform, as least residues modulo q.
pub type Poly = [u64; 256];

/// H(parts, N): SHAKE256.
pub fn h<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let mut xof = Shake256::default();
    parts.iter().for_each(|part| xof.update(part));
    let mut out = [0; N];
    xof.finalize_xof().read(&mut out);
    out
}

/// zeta^brv8(m) for m < 256.
pub static ZETAS: LazyLock<Poly> =
    LazyLock::new(|| core::array::from_fn(|m| pow_mod(1753, (m as u8).reverse_bits().into(), Q)));

/// NTT (Algorithm 41).
pub fn ntt(mut w: Poly) -> Poly {
    let (mut m, mut len) = (0, 128);
    while len >= 1 {
        for start in (0..256).step_by(2 * len) {
            m += 1;
            for j in start..start + len {
                let t = ZETAS[m] * w[j + len] % Q;
                w[j + len] = (w[j] + Q - t) % Q;
                w[j] = (w[j] + t) % Q;
            }
        }
        len /= 2;
    }
    w
}

/// Entry (r, s) of ExpandA (Algorithms 30 and 32), unless it reads more than this many draws of 3 bytes.
pub fn matrix_entry(rho: &[u8], r: u8, s: u8, most: usize) -> Option<Poly> {
    let mut xof = Shake128::default();
    xof.update(rho);
    xof.update(&[s, r]);
    let mut stream = xof.finalize_xof();
    let draw = |_| {
        let mut b = [0; 4];
        stream.read(&mut b[..3]);
        u64::from(u32::from_le_bytes(b) & 0x7f_ffff)
    };
    let kept: Vec<u64> = (0..most).map(draw).filter(|&z| z < Q).take(256).collect();
    kept.try_into().ok()
}

/// t1[k] of a public key (Algorithm 23).
pub fn t1(key: &[u8], k: usize) -> Poly {
    let words = words_of(&key[32 + 320 * k..32 + 320 * (k + 1)]);
    core::array::from_fn(|u| field(&words, 10 * u, 10) as u64)
}

/// SampleInBall (Algorithm 29), unless it reads more than this many bytes of its stream.
pub fn sample_in_ball(seed: &[u8], most: usize) -> Option<Poly> {
    let mut xof = Shake256::default();
    xof.update(seed);
    let mut stream = vec![0; most];
    xof.finalize_xof().read(&mut stream);
    let (signs, mut places) = (words_of(&stream[..8])[0], stream[8..].iter().map(|&b| usize::from(b)));
    let mut c = [0; 256];
    for i in 207..256 {
        let j = places.find(|&j| j <= i)?;
        c[i] = c[j];
        c[j] = if (signs >> (i - 207)) & 1 == 1 { Q - 1 } else { 1 };
    }
    Some(c)
}
