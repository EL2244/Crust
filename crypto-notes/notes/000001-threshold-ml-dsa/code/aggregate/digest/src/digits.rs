//! A signature as eleven polynomials with small coefficients.
use mldsa::encode::{sig_decode, sig_encode};
use mldsa::hash::{commitment_hash, mu_internal};
use mldsa::ring::{self, Poly, Q};
use mldsa::sample::try_challenge;
use mldsa::{Hint, PublicKey, Set};

/// Digits 0 to 4 are the low parts of z, digits 5 to 9 its high parts, and digit 10 holds the hint and the
/// challenge. Digit i stands in row i / 6 and column i % 6 of the matrix X.
pub type Digits = [[u16; 256]; 11];
/// The greatest value of each digit.
pub const BOUND: [u16; 11] = [1654, 1654, 1654, 1654, 1654, 1022, 1022, 1022, 1022, 1022, 255];
/// The greatest size of a coefficient of z that the verifier accepts, gamma1 - beta - 1.
const Z_MAX: u32 = 524091;
const SET: Set = Set::MlDsa65;

/// A 20-bit code for a value from 0 to 1,048,182, in which the top bit weighs 523,895. Each 20-bit string
/// stands for a value in this range, so a circuit on the bits needs no range check.
pub(crate) fn code(z: u64) -> u64 {
    if z < 524288 { z } else { z - 523895 + 524288 }
}

/// The value of a 20-bit code.
pub(crate) fn uncode(y: u64) -> u64 {
    y % 524288 + 523895 * (y / 524288)
}

/// Six bits of the hint, and two whose difference is the challenge's coefficient.
fn last_digit(h: &[Hint; 6], c: &Poly, u: usize) -> u16 {
    let mut x: u16 = 0;
    for k in 0..6 {
        if h[k][u] {
            x += 1 << k;
        }
    }
    if c[u] == 1 {
        x += 64;
    }
    if c[u] == Q - 1 {
        x += 128;
    }
    x
}

/// The digits of a response z of size at most Z_MAX, a hint h and a challenge c.
fn digits_of(z: &[Poly; 5], h: &[Hint; 6], c: &Poly) -> Digits {
    let mut x = [[0; 256]; 11];
    for u in 0..256 {
        for m in 0..5 {
            let y = code(ring::add(z[m][u], Z_MAX) as u64);
            x[m][u] = (y % 1024 + 631 * (y / 524288)) as u16;
            x[5 + m][u] = (y / 1024 % 512 + 511 * (y / 524288)) as u16;
        }
        x[10][u] = last_digit(h, c, u);
    }
    x
}

/// The digits of an ML-DSA-65 signature. It fails on another length, a malformed hint or a z out of range,
/// and if SampleInBall needs more than 256 bytes.
pub fn pack(sig: &[u8]) -> Option<Digits> {
    let mut z = [[0; 256]; 5];
    let mut h = [[false; 256]; 6];
    if !sig_decode(SET, sig, &mut z, &mut h) || ring::vector_norm(&z, 5) > Z_MAX {
        return None;
    }
    let (c, found) = try_challenge(SET, sig);
    if found { Some(digits_of(&z, &h, &c)) } else { None }
}

/// Whether each digit is at most its bound.
pub fn in_range(x: &Digits) -> bool {
    let mut good = true;
    for i in 0..11 {
        for u in 0..256 {
            if x[i][u] > BOUND[i] {
                good = false;
            }
        }
    }
    good
}

fn response_of(x: &Digits) -> [Poly; 5] {
    let mut z = [[0; 256]; 5];
    for m in 0..5 {
        for u in 0..256 {
            z[m][u] = ring::sub(x[m][u] as u32 + 1024 * x[5 + m][u] as u32, Z_MAX);
        }
    }
    z
}

fn hint_of(x: &Digits) -> [Hint; 6] {
    let mut h = [[false; 256]; 6];
    for k in 0..6 {
        for u in 0..256 {
            h[k][u] = (x[10][u] >> k) % 2 == 1;
        }
    }
    h
}

fn challenge_of(x: &Digits) -> Poly {
    let mut c = [0; 256];
    for u in 0..256 {
        c[u] = ring::sub(x[10][u] as u32 / 64 % 2, x[10][u] as u32 / 128 % 2);
    }
    c
}

/// The signature that digits give under a key and a formatted message M'. It fails on digits out of range, a
/// key of another length or more than 55 hints, and if ExpandA passes its bound.
pub fn unpack(pk: &[u8], formatted: &[u8], x: &Digits) -> Option<[u8; 3309]> {
    if !in_range(x) {
        return None;
    }
    match PublicKey::expand(SET, pk) {
        Some(key) => assemble(&key, formatted, x),
        None => None,
    }
}

/// Reads z, h and c back, and computes the commitment hash as the verifier does.
fn assemble(key: &PublicKey, formatted: &[u8], x: &Digits) -> Option<[u8; 3309]> {
    let z = response_of(x);
    let h = hint_of(x);
    let mut w1 = [[0; 256]; 6];
    key.recompute_for(&challenge_of(x), &z, &h, &mut w1);
    let c_tilde = commitment_hash(SET, &mu_internal(&key.tr, formatted), &w1);
    let mut sig = [0; 3309];
    if sig_encode(SET, &c_tilde, &z, &h, &mut sig) { Some(sig) } else { None }
}
