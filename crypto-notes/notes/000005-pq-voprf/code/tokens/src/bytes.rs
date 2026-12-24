//! Byte strings. Only `ct_eq` and the functions that copy are for secret data.

use alloc::vec::Vec;
use sylvanite_ct::public64;

/// Whether the strings are equal. Only the lengths and the verdict become public; every caller acts on it.
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut x = 0u8;
    let mut i = 0;
    while i < a.len() {
        x |= a[i] ^ b[i];
        i += 1;
    }
    public64(0u64.wrapping_sub(x as u64) >> 63) == 0
}

pub fn eq(a: &[u8], b: &[u8]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

/// Whether the list holds x.
pub fn listed(list: &[Vec<u8>], x: &[u8]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < list.len() {
        found = eq(&list[i], x);
        i += 1;
    }
    found
}

pub fn starts_with(a: &[u8], head: &[u8]) -> bool {
    head.len() <= a.len() && eq(&a[..head.len()], head)
}

/// ASCII letters in lower case.
pub fn lower(a: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() {
        let c = a[i];
        out.push(if c >= 65 && c <= 90 { c + 32 } else { c });
        i += 1;
    }
    out
}

pub fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}

/// Lower-case hexadecimal digits.
pub fn hex(a: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() {
        let (h, l) = (a[i] >> 4, a[i] & 15);
        out.push(if h < 10 { h + 48 } else { h + 87 });
        out.push(if l < 10 { l + 48 } else { l + 87 });
        i += 1;
    }
    out
}

/// Decimal digits without leading zeros.
pub fn decimal(x: u64) -> Vec<u8> {
    let mut out = Vec::new();
    let mut y = x;
    while y >= 10 {
        out.push(48 + (y % 10) as u8);
        y /= 10;
    }
    out.push(48 + y as u8);
    out.reverse();
    out
}

fn add_digit(x: u64, c: u8) -> Option<u64> {
    if c >= 48 && c <= 57 && x <= (u64::MAX - (c - 48) as u64) / 10 { Some(10 * x + (c - 48) as u64) } else { None }
}

/// One or more decimal digits with a value below 2^64.
pub fn parse_decimal(a: &[u8]) -> Option<u64> {
    let mut ok = a.len() > 0;
    let mut x = 0u64;
    let mut i = 0;
    while ok && i < a.len() {
        match add_digit(x, a[i]) {
            Some(y) => x = y,
            None => ok = false,
        }
        i += 1;
    }
    if ok { Some(x) } else { None }
}

pub fn put16(out: &mut Vec<u8>, x: u16) {
    out.extend_from_slice(&x.to_be_bytes());
}

pub fn put64(out: &mut Vec<u8>, x: u64) {
    out.extend_from_slice(&x.to_be_bytes());
}

/// The first n bytes and the rest.
pub fn take(b: &[u8], n: usize) -> Option<(&[u8], &[u8])> {
    if n <= b.len() { Some((&b[..n], &b[n..])) } else { None }
}

pub fn get64(b: &[u8]) -> Option<(u64, &[u8])> {
    if b.len() < 8 {
        None
    } else {
        let high = 256 * (256 * (256 * b[0] as u64 + b[1] as u64) + b[2] as u64) + b[3] as u64;
        let low = 256 * (256 * (256 * b[4] as u64 + b[5] as u64) + b[6] as u64) + b[7] as u64;
        Some((0x1_0000_0000 * high + low, &b[8..]))
    }
}

/// x is shorter than 2^16 bytes.
pub fn put_vec16(out: &mut Vec<u8>, x: &[u8]) {
    put16(out, x.len() as u16);
    out.extend_from_slice(x);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimals() {
        for x in [0, 9, 10, 1100, u64::MAX] {
            assert_eq!(parse_decimal(&decimal(x)), Some(x));
        }
        assert_eq!(decimal(1100), b"1100");
        for s in [&b""[..], b"+1", b"1 ", b"18446744073709551616", b"1/", b"1:"] {
            assert_eq!(parse_decimal(s), None);
        }
        assert!(ct_eq(b"ab", b"ab") && !ct_eq(b"ab", b"ac") && !ct_eq(b"a", b"ab") && ct_eq(b"", b""));
    }

    #[test]
    fn edges() {
        assert!(starts_with(b"ab", b"ab") && starts_with(b"ab", b"a") && !starts_with(b"a", b"ab"));
        let all: Vec<u8> = (0..=255).collect();
        assert_eq!(lower(&all), all.to_ascii_lowercase());
        let mut out = Vec::new();
        put_vec16(&mut out, &[7; 0x1234]);
        assert_eq!((&out[..3], out.len()), (&[0x12, 0x34, 7][..], 0x1236));
    }
}
