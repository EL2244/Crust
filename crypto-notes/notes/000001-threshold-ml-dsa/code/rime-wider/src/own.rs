//! Rime's own test and key check, for the rows that take them: each signer accepts with probability about
//! min(1, exp(-e / Z)) on its scaled rest, where e includes Z ln M, and the key check bounds c times the rest
//! on average over challenges. The calls pass on to code/rime's, and the key check first tests the range.
use crate::params::K;
use crate::params::L;
use crate::piece::Long;
use crate::piece::Vector;
use mldsa::Poly;
use rime::parts;

/// The parameter set of ML-DSA, for code/rime's calls.
const SET: u8 = 65;

/// A vector of code/rime from small coefficients. Values must lie below 2^31 in size.
fn vector(x: &[[i32; 256]]) -> parts::Vector {
    let mut out = parts::Vector::zero(SET);
    let (one, two) = out.parts();
    for l in 0..L {
        one[l] = x[l];
    }
    for l in 0..K {
        two[l] = x[L + l];
    }
    out
}

/// Scale(r) = (r1, 4 r2) of a scaled rest, as code/rime's test and key check read it. The key check refuses a rest with
/// a coefficient of 2^29 or more in size, so they fit.
fn scaled(r: &Long) -> parts::Vector {
    let mut small = crate::wipe::Wiped::new(vec![[0i32; 256]; L + K]);
    for l in 0..L + K {
        for j in 0..256 {
            small.0[l][j] = r[l][j] as i32;
        }
    }
    parts::scaled(SET, &vector(&small.0))
}

/// Whether every coefficient of a scaled rest is below 2^29 in size, as Rime's scaling needs.
pub(crate) fn in_range(r: &Long) -> bool {
    let mut inside = true;
    for l in 0..L + K {
        for j in 0..256 {
            inside &= (r[l][j] < 1 << 29) & (r[l][j] > -(1 << 29));
        }
    }
    inside
}

/// The key check on a rest scaled by D, with the row's integers.
pub(crate) fn key_check(nb: u32, nom: u64, tilt: i64, off: i64, r: &Long) -> bool {
    // Rime's scaling serves values below 2^29, where 4 r of the second part still fits in 32 bits, so the check refuses
    // a rest with a coefficient of 2^29 or more in size.
    let inside = in_range(r);
    // The key check's answer is public, as Load's refusal shows it.
    ct::open(ct::open(inside) && parts::key_check(SET, nb, nom, tilt, off, &scaled(r)))
}

/// The thresholds of the test for Z = 64 D^2 V.
pub(crate) fn trials(z: u64) -> [u64; 64] {
    parts::trials(z)
}

/// The accept bit for a nonce, a challenge in 0..q-1 and a rest scaled by den, on 512 bytes of coins.
pub(crate) fn accept(
    den: u64,
    ln_mz: u64,
    trials: &[u64; 64],
    y: &Vector,
    c: &Poly,
    r: &Long,
    coin: &[u8],
) -> u8 {
    let mut challenge = [0i32; 256];
    for j in 0..256 {
        challenge[j] = mldsa::ring::centre(c[j]);
    }
    let w = parts::times(SET, &challenge, &scaled(r));
    let e = parts::exponent(den, ln_mz, &vector(y), &w, parts::energy(&w));
    let mut words = [0u64; 64];
    for m in 0..64 {
        let mut b = [0u8; 8];
        b.copy_from_slice(&coin[8 * m..8 * m + 8]);
        words[m] = u64::from_le_bytes(b);
    }
    ct::open(u8::from(parts::accept(trials, e, &words)))
}
