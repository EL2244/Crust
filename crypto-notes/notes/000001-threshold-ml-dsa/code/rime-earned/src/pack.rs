//! Encodings: bit strings, digits in groups with a modulus of its own on row 0, and digits read from a stream by
//! rejection.
use crate::Abort;
use crate::params::Row;
use crate::wipe::Wiped;

/// a, then b.
pub(crate) fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Bytes of a string of k bits.
pub(crate) fn bits_len(k: usize) -> usize {
    k.div_ceil(8)
}
/// Appends a string of public bits.
pub(crate) fn put_bits(out: &mut Vec<u8>, bits: &[bool]) {
    let at = out.len();
    out.resize(at + bits_len(bits.len()), 0);
    for j in 0..bits.len() {
        out[at + j / 8] |= u8::from(bits[j]) << (j % 8);
    }
}
/// The k bits of a string of their length, whose unused bits are zero.
pub(crate) fn take_bits(b: &[u8], k: usize) -> Result<Vec<bool>, Abort> {
    if b.len() != bits_len(k) || (k % 8 != 0 && b[k / 8] >> (k % 8) != 0) {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(k);
    for j in 0..k {
        out.push((b[j / 8] >> (j % 8)) & 1 == 1);
    }
    Ok(out)
}
/// The number of set bits.
pub(crate) fn ones(bits: &[bool]) -> usize {
    let mut count = 0;
    for j in 0..bits.len() {
        count += usize::from(bits[j]);
    }
    count
}

/// room: bytes of a string from which n digits below the modulus are read.
pub(crate) fn room(modulus: u32, n: usize) -> usize {
    256 * n / (256 / modulus * modulus) as usize + 8 * n.isqrt() + 64
}
/// Digits, or None if the string runs out. The digits can be secret, and the refused bytes are independent of them.
pub(crate) fn digits(b: &[u8], modulus: u32, n: usize) -> Option<Wiped<Vec<u8>>> {
    let (top, inverse) = (256 / modulus * modulus, 65536 / modulus + 1);
    let (mut out, mut at) = (Wiped::new(vec![0u8; n + 1]), 0);
    for x in 0..b.len() {
        let byte = u32::from(b[x]);
        out.0[at] = byte.wrapping_sub((byte.wrapping_mul(inverse) >> 16).wrapping_mul(modulus)) as u8;
        let kept = ct::open(byte.wrapping_sub(top) >> 31) as usize;
        at += kept & usize::from(at < n);
    }
    out.0[n] = 0;
    out.0.truncate(n);
    if at == n { Some(out) } else { None }
}

/// M^g, for M^g at most 2^64.
fn power(modulus: u32, g: usize) -> u128 {
    let mut p = 1u128;
    for _ in 0..g {
        p *= u128::from(modulus);
    }
    p
}
/// The bit length of M^g - 1.
fn width(modulus: u32, g: usize) -> usize {
    128 - (power(modulus, g) - 1).leading_zeros() as usize
}
/// The least size of a group with the fewest bits for each digit.
fn group(modulus: u32) -> usize {
    let (mut best, mut g) = (1, 2);
    while power(modulus, g - 1) * u128::from(modulus) <= 1 << 64 {
        if width(modulus, g) * best < width(modulus, best) * g {
            best = g;
        }
        g += 1;
    }
    best
}
/// Bytes of n digits in groups.
fn grouped_len(modulus: u32, n: usize) -> usize {
    let g = group(modulus);
    (n / g * width(modulus, g) + width(modulus, n % g)).div_ceil(8)
}
fn group_value(v: &[u16], modulus: u32) -> u128 {
    let mut x = 0u128;
    for i in 0..v.len() {
        x = x * u128::from(modulus) + u128::from(v[v.len() - 1 - i]);
    }
    x
}
/// Enc: appends public digits below the modulus.
fn put_groups(out: &mut Vec<u8>, v: &[u16], modulus: u32) {
    let (g, mut held, mut count, mut at) = (group(modulus), 0u128, 0, 0);
    let full = width(modulus, g);
    while at < v.len() {
        let end = if v.len() - at > g { at + g } else { v.len() };
        held |= group_value(&v[at..end], modulus) << count;
        count += if end - at == g { full } else { width(modulus, end - at) };
        while count >= 8 {
            out.push(held as u8);
            held >>= 8;
            count -= 8;
        }
        at = end;
    }
    if count > 0 {
        out.push(held as u8);
    }
}
/// Appends the count digits of x, and says whether they are all of it.
fn split_group(mut x: u64, modulus: u32, count: usize, out: &mut Vec<u16>) -> bool {
    for _ in 0..count {
        out.push((x % u64::from(modulus)) as u16);
        x /= u64::from(modulus);
    }
    x == 0
}
/// The n digits of a string of their length, if it is their one encoding.
fn take_groups(b: &[u8], modulus: u32, n: usize) -> Result<Vec<u16>, Abort> {
    let (g, mut held, mut count, mut at, mut fine) = (group(modulus), 0u128, 0, 0, true);
    let full = width(modulus, g);
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let size = if n - out.len() > g { g } else { n - out.len() };
        let bits = if size == g { full } else { width(modulus, size) };
        while count < bits {
            held |= u128::from(b[at]) << count;
            at += 1;
            count += 8;
        }
        fine &= split_group((held & ((1 << bits) - 1)) as u64, modulus, size, &mut out);
        held >>= bits;
        count -= bits;
    }
    if fine && held == 0 { Ok(out) } else { Err(Abort::Malformed) }
}

/// lenA and lenB.
pub(crate) fn coarse_len(row: &Row) -> usize {
    row.places() / 2 + grouped_len(row.l0, 256) + grouped_len(row.l, row.places() - 256)
}
pub(crate) fn fine_len(row: &Row) -> usize {
    grouped_len(row.fine, row.refined())
}
/// EncA: appends a public value below 16 L* for each place.
pub(crate) fn put_coarse(out: &mut Vec<u8>, row: &Row, v: &[u16]) {
    let places = row.places();
    let mut low = Vec::with_capacity(places);
    for p in 0..places / 2 {
        let l = row.steps(2 * p) as u16;
        out.push((v[2 * p] / l + 16 * (v[2 * p + 1] / l)) as u8);
    }
    for p in 0..places {
        low.push(v[p] % row.steps(p) as u16);
    }
    put_groups(out, &low[..256], row.l0);
    put_groups(out, &low[256..], row.l);
}
/// The values of a string of lenA bytes.
pub(crate) fn take_coarse(row: &Row, b: &[u8]) -> Result<Vec<u16>, Abort> {
    let places = row.places();
    let at = places / 2 + grouped_len(row.l0, 256);
    let mut v = take_groups(&b[places / 2..at], row.l0, 256)?;
    v.extend_from_slice(&take_groups(&b[at..], row.l, places - 256)?);
    for p in 0..places {
        v[p] += row.steps(p) as u16 * u16::from((b[p / 2] >> (4 * (p % 2))) & 15);
    }
    Ok(v)
}
/// EncB: appends a public value below L'' for each refined place.
pub(crate) fn put_fine(out: &mut Vec<u8>, row: &Row, v: &[u16]) {
    put_groups(out, v, row.fine);
}
/// The values of a string of lenB bytes.
pub(crate) fn take_fine(row: &Row, b: &[u8]) -> Result<Vec<u16>, Abort> {
    take_groups(b, row.fine, row.refined())
}
/// The integer of eight bytes from place at on.
pub(crate) fn number(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3], b[at + 4], b[at + 5], b[at + 6], b[at + 7]])
}
/// The 64 bytes from place at on.
pub(crate) fn digest_at(b: &[u8], at: usize) -> [u8; 64] {
    let mut out = [0; 64];
    out.copy_from_slice(&b[at..at + 64]);
    out
}

#[cfg(feature = "trial-rows")]
pub mod units;
