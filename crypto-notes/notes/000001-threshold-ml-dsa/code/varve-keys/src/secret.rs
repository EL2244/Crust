//! From shared uniform values to the secret of an ML-KEM key, and its packed form.
use crate::ring::VECTOR;
use varve::field::{P, add, inverse, mul, sub};
use varve::setup::TAIL;
use zeroize::Zeroizing;

/// The values a of one key: 8,192 signs and room for 32 zeros.
pub const SQUARES: usize = 8 * VECTOR + 32;
/// The digits of the seed of the matrix.
pub const DIGITS: usize = 44;
/// The inverse of 2.
const HALF: u16 = 1665;

/// For each value with a root in [1, 1664], the inverse of that root, and 0 for the others.
pub fn inverse_roots() -> Vec<u16> {
    let mut out = vec![0; P as usize];
    for y in 1..1665 {
        out[mul(y, y) as usize] = inverse(y);
    }
    out
}

/// Adds half of each sign to its coefficient. It says whether the view gets a key.
fn add_signs(a: &[u16], squares: &[u16], inverse_roots: &[u16], out: &mut [u16]) -> bool {
    let mut used = 0;
    let mut roots = true;
    for i in 0..SQUARES {
        let by = inverse_roots[squares[i] as usize];
        roots = roots && (squares[i] == 0 || by != 0);
        if by != 0 && used < 8 * VECTOR {
            let old = out[used / 4];
            out[used / 4] = add(old, mul(mul(a[i], by), HALF));
            used += 1;
        }
    }
    roots && used == 8 * VECTOR
}

/// s and then e, from the values a (or a party's points of them) and their public squares. An a with square 0
/// is skipped, a sign is a over the root of its square, and a coefficient is half the sum of four signs. There is
/// no key with over 32 zeros or with a square that has no root.
pub fn secret(a: &[u16], squares: &[u16], inverse_roots: &[u16]) -> Option<Zeroizing<Vec<u16>>> {
    let mut out = Zeroizing::new(vec![0; 2 * VECTOR]);
    if add_signs(a, squares, inverse_roots, &mut out) { Some(out) } else { None }
}

/// P x + digit, modulo 2^256.
fn times_p_plus(x: &mut [u8; 32], digit: u16) {
    let mut carry = digit as u32;
    for b in 0..32 {
        let sum = x[b] as u32 * P + carry;
        x[b] = sum as u8;
        carry = sum >> 8;
    }
}

/// The low 256 bits, low byte first, of the number with these digits in base P, lowest digit first.
pub fn matrix_seed(digits: &[u16]) -> [u8; 32] {
    let mut out = [0; 32];
    for k in 0..digits.len() {
        times_p_plus(&mut out, digits[digits.len() - 1 - k]);
    }
    out
}

/// Value g is the sum of 5^l (s[5g + l] + 2) over l below 5, where places past the end add nothing.
pub fn pack(s: &[u16]) -> Vec<u16> {
    let mut out = vec![0; TAIL];
    let powers = [1, 5, 25, 125, 625];
    for i in 0..VECTOR {
        let old = out[i / 5];
        out[i / 5] = add(old, mul(powers[i % 5], add(s[i], 2)));
    }
    out
}

/// The s with coefficients in [-2, 2] that packs to this public vector, if there is one.
pub fn unpack(packed: &[u16]) -> Option<Vec<u16>> {
    if packed.len() != TAIL || packed[TAIL - 1] >= 625 {
        return None;
    }
    let mut out = Vec::with_capacity(VECTOR);
    let mut canonical = true;
    let powers = [1, 5, 25, 125, 625];
    for i in 0..VECTOR {
        canonical = canonical && packed[i / 5] < 3125;
        out.push(sub(packed[i / 5] / powers[i % 5] % 5, 2));
    }
    if canonical { Some(out) } else { None }
}

/// Whether all coefficients of a public vector lie in [-2, 2].
pub fn short(v: &[u16]) -> bool {
    let mut all = true;
    for i in 0..v.len() {
        all = all && add(v[i], 2) <= 4;
    }
    all
}
