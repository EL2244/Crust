//! Sums below a modulus with no branch on a value.

/// m if x is negative as a signed word, and else 0, for x of size below 2^62 and m equal to 0 or 1 modulo 4. The top two
/// bits of such an x read 0 or 3, and the word 0 - 3 lacks bit 1 alone, as m does.
#[inline(always)]
pub const fn if_negative(x: u64, m: u64) -> u64 {
    m & 0u64.wrapping_sub(x >> 62)
}

/// a - b modulo m, for a below m and b at most m, where m is below 2^62 and equals 0 or 1 modulo 4.
#[inline(always)]
pub const fn sub_mod(a: u64, b: u64, m: u64) -> u64 {
    let x = a.wrapping_sub(b);
    x.wrapping_add(if_negative(x, m))
}

/// a + b modulo such an m, for a and b below m.
#[inline(always)]
pub const fn add_mod(a: u64, b: u64, m: u64) -> u64 {
    // b is below m, so the difference cannot wrap.
    sub_mod(a, m.wrapping_sub(b), m)
}

/// Adds b to a, value by value.
pub fn add_all(a: &mut [u64], b: &[u64], m: u64) {
    for i in 0..a.len() {
        a[i] = add_mod(a[i], b[i], m);
    }
}

/// Takes b from a, value by value.
pub fn sub_all(a: &mut [u64], b: &[u64], m: u64) {
    for i in 0..a.len() {
        a[i] = sub_mod(a[i], b[i], m);
    }
}
