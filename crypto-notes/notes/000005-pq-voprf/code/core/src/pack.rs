//! Lossy compression mod q and bit packing into u64 words, least significant bit first.
use crate::zq::{Tw, Zq};
use alloc::vec::Vec;

/// round(2^d x / q) mod 2^d for x < q and d <= 32. w is the multiplier for 2^d.
#[inline(always)]
fn compress_tw(z: &Zq, w: Tw, x: u64, d: u32) -> u64 {
    let h = z.q >> 1;
    let r = z.add(z.mul_tw(w, x), h);
    // 2^d x + h - r is q times the quotient.
    h.wrapping_sub(r).wrapping_mul(z.qi) & ((1u64 << d) - 1)
}

/// round(q y / 2^d), halves up, for y < 2^d and 1 <= d <= 32. Below q if 2^d <= q.
#[inline(always)]
pub fn decompress(z: &Zq, y: u64, d: u32) -> u64 {
    let lo = (z.q & 0xffff_ffff) * y + (1u64 << (d - 1));
    ((z.c * y) << (32 - d)) + (lo >> d)
}

pub fn compress_vec(z: &Zq, a: &[u64], d: u32) -> Vec<u64> {
    let w = z.tw(1u64 << d);
    let n = a.len();
    let mut r = alloc::vec![0u64; n];
    let mut i = 0;
    while i < n {
        r[i] = compress_tw(z, w, a[i], d);
        i += 1;
    }
    r
}

pub fn decompress_vec(z: &Zq, a: &[u64], d: u32) -> Vec<u64> {
    let n = a.len();
    let mut r = alloc::vec![0u64; n];
    let mut i = 0;
    while i < n {
        r[i] = decompress(z, a[i], d);
        i += 1;
    }
    r
}

/// The number of words that hold n values of the given width.
pub fn packed_words(bits: u32, n: usize) -> usize {
    (n * bits as usize + 63) / 64
}

/// Appends packed_words(bits, v.len()) words, zero padded. 1 <= bits <= 64; entries below 2^bits.
pub fn pack(bits: u32, v: &[u64], out: &mut Vec<u64>) {
    let mut acc = 0u64;
    let mut nb = 0u32;
    let mut i = 0;
    while i < v.len() {
        let x = v[i];
        acc += x << nb;
        nb += bits;
        if nb >= 64 {
            out.push(acc);
            nb -= 64;
            acc = (x >> 1) >> (bits - nb - 1);
        }
        i += 1;
    }
    if nb > 0 {
        out.push(acc);
    }
}

/// Reads n values from the packed_words(bits, n) words that start at pos.
/// None if the words are missing, a value is not below bound, or a padding bit is set.
pub fn unpack(bits: u32, n: usize, bound: u64, w: &[u64], pos: usize) -> Option<Vec<u64>> {
    let k = packed_words(bits, n);
    if pos > w.len() || w.len() - pos < k {
        return None;
    }
    let mask = u64::MAX >> (64 - bits);
    let mut r = alloc::vec![0u64; n];
    let mut ok = true;
    let mut acc = 0u64;
    let mut nb = 0u32;
    let mut p = pos;
    let mut i = 0;
    while i < n {
        let x;
        if nb >= bits {
            x = acc & mask;
            acc >>= bits;
            nb -= bits;
        } else {
            let y = w[p];
            p += 1;
            x = (acc + (y << nb)) & mask;
            acc = (y >> 1) >> (bits - nb - 1);
            nb += 64 - bits;
        }
        ok &= x < bound;
        r[i] = x;
        i += 1;
    }
    if ok && acc == 0 {
        Some(r)
    } else {
        None
    }
}

/// Appends the words as little-endian bytes.
pub fn words_to_bytes(w: &[u64], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < w.len() {
        let x = w[i];
        out.push(x as u8);
        out.push((x >> 8) as u8);
        out.push((x >> 16) as u8);
        out.push((x >> 24) as u8);
        out.push((x >> 32) as u8);
        out.push((x >> 40) as u8);
        out.push((x >> 48) as u8);
        out.push((x >> 56) as u8);
        i += 1;
    }
}

fn word_at(b: &[u8], o: usize) -> u64 {
    (b[o] as u64)
        + ((b[o + 1] as u64) << 8)
        + ((b[o + 2] as u64) << 16)
        + ((b[o + 3] as u64) << 24)
        + ((b[o + 4] as u64) << 32)
        + ((b[o + 5] as u64) << 40)
        + ((b[o + 6] as u64) << 48)
        + ((b[o + 7] as u64) << 56)
}

/// Little-endian words; None unless the length is a multiple of 8.
pub fn bytes_to_words(b: &[u8]) -> Option<Vec<u64>> {
    if b.len() % 8 != 0 {
        return None;
    }
    let n = b.len() / 8;
    let mut r = alloc::vec![0u64; n];
    let mut i = 0;
    while i < n {
        r[i] = word_at(b, 8 * i);
        i += 1;
    }
    Some(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rnd(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }
    #[test]
    fn compress_matches_u128() {
        let mut s = 7u64;
        for q in [1073479681u64, 35154307317761, 4293918721, (65535u64 << 32) + 1] {
            let z = Zq::new(q);
            for d in 1..=32u32 {
                for t in 0..2000u64 {
                    let x = if t < 3 { [0, q - 1, q / 2][t as usize] } else { rnd(&mut s) % q };
                    let e = ((((x as u128) << (d + 1)) + q as u128) / (2 * q as u128)) % (1 << d);
                    assert_eq!(compress_vec(&z, &[x], d)[0], e as u64);
                    let y = if t == 0 { (1u64 << d) - 1 } else { rnd(&mut s) % (1 << d) };
                    let e = (q as u128 * y as u128 + (1 << (d - 1))) >> d;
                    assert_eq!(decompress(&z, y, d), e as u64);
                }
            }
        }
    }
    #[test]
    fn pack_round_trip() {
        let mut s = 9u64;
        for bits in 1..=64u32 {
            for n in 0..70usize {
                let v: Vec<u64> = (0..n).map(|_| (rnd(&mut s) >> (64 - bits)).min(u64::MAX - 1)).collect();
                let mut w = alloc::vec![5u64];
                pack(bits, &v, &mut w);
                assert_eq!(w.len(), 1 + packed_words(bits, n));
                for (i, x) in v.iter().enumerate() {
                    for b in 0..bits as usize {
                        let o = i * bits as usize + b;
                        assert_eq!((w[1 + o / 64] >> (o % 64)) & 1, (x >> b) & 1);
                    }
                }
                assert_eq!(unpack(bits, n, u64::MAX, &w, 1), Some(v.clone()));
                if let Some(&m) = v.iter().max() {
                    assert_eq!(unpack(bits, n, m, &w, 1), None);
                    assert_eq!(unpack(bits, n, u64::MAX, &w[..w.len() - 1], 1), None);
                }
                if n * bits as usize % 64 != 0 {
                    *w.last_mut().unwrap() |= 1 << 63;
                    assert_eq!(unpack(bits, n, u64::MAX, &w, 1), None);
                }
                let mut b = Vec::new();
                words_to_bytes(&w, &mut b);
                assert_eq!(b[..8], 5u64.to_le_bytes());
                assert_eq!(bytes_to_words(&b), Some(w));
            }
        }
    }

    #[test]
    fn words_for_wide_values() {
        assert_eq!([packed_words(256, 1), packed_words(300, 3)], [4, 15]);
    }
}
