//! Values mod q as bytes.
use crate::Abort;
use crate::shape::{SEED, SEED_LEN};
use mldsa::Q;

/// Bytes of n values at 23 bits.
pub const fn packed(n: usize) -> usize {
    (23 * n + 7) / 8
}

/// Appends the values at 23 bits each, low end first, and fills the last byte with zero bits. It takes the room first,
/// so that no freed block holds the first values.
pub fn put_values(out: &mut Vec<u8>, values: &[u32]) {
    out.reserve(23 * (values.len() / 8) + packed(values.len() % 8));
    let mut held: u64 = 0;
    let mut bits = 0;
    for i in 0..values.len() {
        held |= (values[i] as u64) << bits;
        bits += 23;
        while bits >= 8 {
            out.push(held as u8);
            held >>= 8;
            bits -= 8;
        }
    }
    if bits > 0 {
        out.push(held as u8);
    }
}

/// Reads n values, which must fill the bytes, lie below q and leave only zero bits. For public data.
pub fn get_values(bytes: &[u8], n: usize) -> Result<Vec<u32>, Abort> {
    if bytes.len() != packed(n) {
        return Err(Abort::Malformed);
    }
    let mut values = Vec::with_capacity(n);
    let mut held: u64 = 0;
    let mut bits = 0;
    let mut at = 0;
    let mut good = true;
    for _ in 0..n {
        while bits < 23 {
            held |= (bytes[at] as u64) << bits;
            at += 1;
            bits += 8;
        }
        let value = (held & 0x7f_ffff) as u32;
        if value >= Q {
            good = false;
        }
        values.push(value);
        held >>= 23;
        bits -= 23;
    }
    if good && held == 0 { Ok(values) } else { Err(Abort::Malformed) }
}

/// The 17 values from place at, three bytes each.
pub fn seed_bytes(values: &[u32], at: usize) -> [u8; SEED_LEN] {
    let mut out = [0; SEED_LEN];
    for j in 0..SEED {
        out[3 * j] = values[at + j] as u8;
        out[3 * j + 1] = (values[at + j] >> 8) as u8;
        out[3 * j + 2] = (values[at + j] >> 16) as u8;
    }
    out
}

/// The 51 bytes from place at.
pub fn seed_at(bytes: &[u8], at: usize) -> [u8; SEED_LEN] {
    let mut out = [0; SEED_LEN];
    out.copy_from_slice(&bytes[at..at + SEED_LEN]);
    out
}

/// Whether each three bytes give a value below q. For public data.
pub fn seeds_fit(bytes: &[u8]) -> bool {
    let mut good = true;
    for j in 0..bytes.len() / 3 {
        if bytes[3 * j] as u32 + 256 * bytes[3 * j + 1] as u32 + 65536 * bytes[3 * j + 2] as u32 >= Q {
            good = false;
        }
    }
    good
}

/// Whether two strings are equal, in time that depends on the lengths alone.
pub fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut differ = 0;
    for i in 0..a.len() {
        differ |= a[i] ^ b[i];
    }
    crate::ext::open(differ == 0)
}

/// Whether all bytes are zero. For public data.
pub fn zero(a: &[u8]) -> bool {
    let mut any = 0;
    for i in 0..a.len() {
        any |= a[i];
    }
    any == 0
}

/// The number in the first four bytes.
pub fn index(bytes: &[u8]) -> Result<usize, Abort> {
    if bytes.len() < 4 {
        return Err(Abort::Malformed);
    }
    Ok(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize)
}
