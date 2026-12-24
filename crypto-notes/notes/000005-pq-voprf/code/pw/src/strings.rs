//! Byte strings and length-prefixed fields, big-endian. Only `same`, `xor` and copies are for secret data.

use crate::fail::Error;
use alloc::vec::Vec;
use sylvanite_ct::public64;

/// Whether the strings are equal. Only the lengths and the verdict become public; every caller acts on it.
pub fn same(a: &[u8], b: &[u8]) -> bool {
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
    let mut equal = a.len() == b.len();
    let mut i = 0;
    while equal && i < a.len() {
        equal = a[i] == b[i];
        i += 1;
    }
    equal
}

/// `b` is at least as long as `a`.
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = a.to_vec();
    let mut i = 0;
    while i < a.len() {
        out[i] ^= b[i];
        i += 1;
    }
    out
}

pub fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}

pub fn put8(out: &mut Vec<u8>, f: &[u8]) -> Result<(), Error> {
    if f.len() < 256 {
        out.push(f.len() as u8);
        out.extend_from_slice(f);
        Ok(())
    } else {
        Err(Error::Malformed)
    }
}

pub fn put_u32(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_be_bytes());
}

pub fn put32(out: &mut Vec<u8>, f: &[u8]) {
    put_u32(out, f.len() as u32);
    out.extend_from_slice(f);
}

/// The readers return a value and the rest of the string.
pub fn take(b: &[u8], n: usize) -> Result<(&[u8], &[u8]), Error> {
    if n <= b.len() { Ok(b.split_at(n)) } else { Err(Error::Malformed) }
}

pub fn get8(b: &[u8]) -> Result<(u8, &[u8]), Error> {
    if b.len() < 1 { Err(Error::Malformed) } else { Ok((b[0], &b[1..])) }
}

pub fn get32(b: &[u8]) -> Result<(u32, &[u8]), Error> {
    if b.len() < 4 {
        Err(Error::Malformed)
    } else {
        Ok((u32::from_be_bytes([b[0], b[1], b[2], b[3]]), &b[4..]))
    }
}

pub fn field8(b: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (n, rest) = get8(b)?;
    take(rest, n as usize)
}

pub fn field32(b: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (n, rest) = get32(b)?;
    take(rest, n as usize)
}

pub fn end(b: &[u8]) -> Result<(), Error> {
    if b.len() == 0 { Ok(()) } else { Err(Error::Malformed) }
}
