//! Sums of products modulo 2^255 - 19, on four words with the low word first, and of signed words.

/// acc + a b + carry, as a low and a high word.
#[inline(always)]
fn mac(acc: u64, a: u64, b: u64, carry: u64) -> (u64, u64) {
    let t = (a as u128).wrapping_mul(b as u128).wrapping_add(acc as u128).wrapping_add(carry as u128);
    (t as u64, (t >> 64) as u64)
}

/// x - m if x is at least m, else x, with no branch.
#[inline(always)]
fn once<const N: usize>(x: [u64; N], m: &[u64; N]) -> [u64; N] {
    let (mut less, mut borrow) = ([0u64; N], false);
    for i in 0..N {
        (less[i], borrow) = x[i].borrowing_sub(m[i], borrow);
    }
    let keep = (borrow as u64).wrapping_neg();
    for i in 0..N {
        less[i] ^= keep & (less[i] ^ x[i]);
    }
    less
}

/// a + b mod m, for a and b under m and m under 2^(64 N - 1).
#[inline(always)]
fn plus<const N: usize>(mut a: [u64; N], b: &[u64; N], m: &[u64; N]) -> [u64; N] {
    let mut carry = false;
    for i in 0..N {
        (a[i], carry) = a[i].carrying_add(b[i], carry);
    }
    once(a, m)
}

/// 2^255 - 19.
pub const P: [u64; 4] = [u64::MAX - 18, u64::MAX, u64::MAX, u64::MAX >> 1];

/// a b mod P.
#[inline(always)]
fn times_p(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut t = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0;
        for j in 0..4 {
            (t[i + j], carry) = mac(t[i + j], a[i], b[j], carry);
        }
        t[i + 4] = carry;
    }
    let (mut x, mut top) = ([0u64; 4], 0);
    for i in 0..4 {
        (x[i], top) = mac(t[i], t[i + 4], 38, top);
    }
    let mut carry = ((top << 1) | (x[3] >> 63)).wrapping_mul(19);
    x[3] &= u64::MAX >> 1;
    for i in 0..4 {
        (x[i], carry) = mac(x[i], carry, 1, 0);
    }
    once(x, &P)
}

/// The sum of the products modulo P, each reduced in full.
#[inline(never)]
pub fn dot_p(a: &[[u64; 4]], b: &[[u64; 4]]) -> [u64; 4] {
    let mut sum = [0; 4];
    for i in 0..a.len().min(b.len()) {
        sum = plus(sum, &times_p(&a[i], &b[i]), &P);
    }
    sum
}

/// The sum of the products of signed words, modulo 2^128.
#[inline(never)]
pub fn dot_words(a: &[i64], b: &[i64]) -> i128 {
    let mut sum = 0i128;
    for i in 0..a.len().min(b.len()) {
        sum = sum.wrapping_add((a[i] as i128).wrapping_mul(b[i] as i128));
    }
    sum
}
