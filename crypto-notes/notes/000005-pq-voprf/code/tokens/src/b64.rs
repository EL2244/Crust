//! Padded base64url (RFC 4648 section 5), in constant time for a given length.

use crate::bytes::ct_eq;
use alloc::vec::Vec;
use sylvanite_ct::{public_bool, wasm_barrier32};

/// v if k < x, else 0, for k, x and v below 256.
fn above(k: u32, x: u32, v: u32) -> u32 {
    wasm_barrier32(k.wrapping_sub(x) >> 8) & v
}

/// The character for the low six bits of y.
fn digit(y: u32) -> u8 {
    let x = y & 63;
    let up = x.wrapping_add(65).wrapping_add(above(25, x, 6)).wrapping_add(above(62, x, 49));
    up.wrapping_sub(above(51, x, 75)).wrapping_sub(above(61, x, 13)) as u8
}

/// c - shift mod 256 if lo < c <= hi, else 0.
fn within(lo: u32, hi: u32, c: u32, shift: u32) -> u32 {
    above(lo, c, 255) & !above(hi, c, 255) & c.wrapping_sub(shift)
}

/// The value of a character, or 0 if it is not in the alphabet.
fn value(b: u8) -> u32 {
    let c = b as u32;
    let letters = within(64, 90, c, 65) | within(96, 122, c, 71);
    letters | within(47, 57, c, 252) | within(44, 45, c, 239) | within(94, 95, c, 32)
}

/// Appends the four characters for three bytes.
fn put(out: &mut Vec<u8>, a: u8, b: u8, c: u8) {
    let x = (a as u32) << 16 | (b as u32) << 8 | c as u32;
    out.push(digit(x >> 18));
    out.push(digit(x >> 12));
    out.push(digit(x >> 6));
    out.push(digit(x));
}

pub fn encode(b: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while b.len() - i >= 3 {
        put(&mut out, b[i], b[i + 1], b[i + 2]);
        i += 3;
    }
    let at = out.len();
    if b.len() - i == 2 {
        put(&mut out, b[i], b[i + 1], 0);
        out[at + 3] = 61;
    } else if b.len() - i == 1 {
        put(&mut out, b[i], 0, 0);
        out[at + 2] = 61;
        out[at + 3] = 61;
    }
    out
}

/// Three bytes for every four characters, with no check.
fn loose(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while s.len() - i >= 4 {
        let x = value(s[i]) << 18 | value(s[i + 1]) << 12 | value(s[i + 2]) << 6 | value(s[i + 3]);
        out.push((x >> 16) as u8);
        out.push((x >> 8) as u8);
        out.push(x as u8);
        i += 4;
    }
    out
}

/// Accepts only what `encode` writes.
pub fn decode(s: &[u8]) -> Option<Vec<u8>> {
    let n = s.len();
    // Public: the padding gives the length of the result.
    let pads = if n < 4 {
        0
    } else if public_bool(s[n - 2] == 61) {
        2
    } else if public_bool(s[n - 1] == 61) {
        1
    } else {
        0
    };
    let all = loose(s);
    let out = all[..all.len() - pads].to_vec();
    if ct_eq(&encode(&out), s) { Some(out) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vectors() {
        let cases: [(&[u8], &[u8]); 8] = [
            (b"", b""),
            (b"f", b"Zg=="),
            (b"fo", b"Zm8="),
            (b"foo", b"Zm9v"),
            (b"foob", b"Zm9vYg=="),
            (b"fooba", b"Zm9vYmE="),
            (b"foobar", b"Zm9vYmFy"),
            (b"\xfb\xff\xbf", b"-_-_"),
        ];
        for (b, s) in cases {
            assert_eq!(encode(b), s);
            assert_eq!(decode(s).unwrap(), b);
        }
        for s in [&b"Zg"[..], b"Zh==", b"Zm9=", b"Z===", b"====", b"+/+/", b"Zg==Zg==", b"Zm9v=", b"Zm=v"] {
            assert!(decode(s).is_none());
        }
        let all: Vec<u8> = (0..=255).collect();
        assert_eq!(decode(&encode(&all)).unwrap(), all);
    }

    #[test]
    fn alphabet() {
        let alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        for c in 0..=255 {
            assert_eq!(value(c) as usize, alphabet.iter().position(|&x| x == c).unwrap_or(0));
            (0..256).for_each(|k| assert_eq!(above(k, c as u32, 255), if k < c as u32 { 255 } else { 0 }));
        }
    }
}
