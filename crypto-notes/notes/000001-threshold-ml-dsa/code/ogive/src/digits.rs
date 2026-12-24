//! Values modulo 16 L where L is no power of two: four bits and a digit below L, with digits in groups, and pads whose
//! digits are read by rejection.
use crate::Abort;
use crate::pack::Bits;
use crate::pack::bits_at;
use crate::pack::holds_bits;
use crate::params::HALF_W;
use crate::wipe::Wiped;
use mldsa::Stream;

/// Bytes of the four high bits of all values of a half, and of the string from which its digits are read.
const HIGH: usize = HALF_W / 2;
const ROOM: usize = 1100;

/// The digits in a group: 13 in 58 bits for L = 22, and 5 in 23 bits for L = 24.
fn group(l: u32) -> usize {
    if l == 22 { 13 } else { 5 }
}
/// The bit length of L^count - 1.
fn width(l: u32, count: usize) -> usize {
    let mut power = 1u64;
    for _ in 0..count {
        power *= u64::from(l);
    }
    64 - (power - 1).leading_zeros() as usize
}
/// The bits of all digits of a half.
fn digit_bits(l: u32) -> usize {
    let g = group(l);
    HALF_W / g * width(l, g) + width(l, HALF_W % g)
}
pub(crate) fn len(l: u32) -> usize {
    HIGH + digit_bits(l).div_ceil(8)
}
/// Appends the public values of a half.
pub(crate) fn put(l: u32, v: &[u16], out: &mut Vec<u8>) {
    let (d, mut bits, mut at) = (l as u16, Bits::new(digit_bits(l)), 0);
    for p in 0..HIGH {
        out.push((v[2 * p] / d + 16 * (v[2 * p + 1] / d)) as u8);
    }
    while at < HALF_W {
        let (count, mut x) = (group(l).min(HALF_W - at), 0u64);
        for i in 0..count {
            x = x * u64::from(l) + u64::from(v[at + count - 1 - i] % d);
        }
        bits.put(x, width(l, count));
        at += count;
    }
    out.extend_from_slice(&bits.bytes.0);
}
/// The values of a string, if it is their one encoding.
pub(crate) fn take(l: u32, b: &[u8]) -> Result<Vec<u16>, Abort> {
    if b.len() != len(l) || !holds_bits(&b[HIGH..], digit_bits(l)) {
        return Err(Abort::Malformed);
    }
    let (mut out, mut from, mut fine) = (Vec::with_capacity(HALF_W), 0, true);
    while out.len() < HALF_W {
        let count = group(l).min(HALF_W - out.len());
        let mut x = bits_at(&b[HIGH..], from, width(l, count));
        from += width(l, count);
        for _ in 0..count {
            let p = out.len();
            out.push(l as u16 * u16::from((b[p / 2] >> (4 * (p % 2))) & 15) + (x % u64::from(l)) as u16);
            x /= u64::from(l);
        }
        fine &= x == 0;
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}
/// Adds to out the digits below L that the bytes of b give, and says whether they fill it. The digits can be secret,
/// and the refused bytes are independent of them.
fn digits(l: u32, b: &[u8], out: &mut [u16]) -> bool {
    let (top, inverse, mut at) = (256 / l * l, 65536 / l + 1, 0);
    for x in 0..b.len() {
        let byte = u32::from(b[x]);
        if ct::open(byte.wrapping_sub(top) >> 31) == 1 && at < out.len() {
            let digit = byte.wrapping_sub((byte.wrapping_mul(inverse) >> 16).wrapping_mul(l));
            out[at] = out[at].wrapping_add(digit as u16);
            at += 1;
        }
    }
    at == out.len()
}
/// The pad of one half from the next bytes of a stream, and whether they suffice.
pub(crate) fn pad(l: u32, stream: &mut Stream, out: &mut [u16]) -> bool {
    let mut b = Wiped::new(vec![0u8; HIGH + ROOM]);
    stream.squeeze(&mut b.0);
    for p in 0..HALF_W {
        out[p] = u16::from((b.0[p / 2] >> (4 * (p % 2))) & 15).wrapping_mul(l as u16);
    }
    digits(l, &b.0[HIGH..], out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::Xof;

    #[test]
    fn a_half_has_one_encoding() {
        for (l, size) in [(22, 813), (24, 826)] {
            let (mut v, mut b) = (vec![0; HALF_W], Vec::new());
            assert!(pad(l, &mut Xof::shake256().with(&[l as u8]).finish(), &mut v));
            v[0] = 16 * l as u16 - 1;
            put(l, &v, &mut b);
            assert!(b.len() == size && len(l) == size && take(l, &b) == Ok(v.clone()));
            assert!(take(l, &b[1..]).is_err() && take(l, &[&b[..], &[0]].concat()).is_err());
            for bit in 0..8 * size {
                let mut c = b.clone();
                c[bit / 8] ^= 1 << (bit % 8);
                if let Ok(w) = take(l, &c) {
                    let mut again = Vec::new();
                    put(l, &w, &mut again);
                    assert!(again == c && w != v && w.iter().all(|&x| u32::from(x) < 16 * l));
                }
            }
            // A group at L^g, and a set bit behind the last group.
            let (g, bits) = if l == 22 { (13, 58) } else { (5, 23) };
            for (group, fine) in [(u64::from(l).pow(g), false), (u64::from(l).pow(g) - 1, true)] {
                let mut c = b.clone();
                let kept = u64::from_le_bytes(c[HIGH..HIGH + 8].try_into().unwrap()) >> bits << bits;
                c[HIGH..HIGH + 8].copy_from_slice(&(kept | group).to_le_bytes());
                assert_eq!(take(l, &c).is_ok(), fine);
            }
            b[size - 1] |= 128;
            assert!(take(l, &b).is_err());
        }
    }

    #[test]
    fn pads_are_uniform_and_a_short_string_fails() {
        for l in [22, 24] {
            let (mut seen, mut v) = (vec![0f64; 16 * l as usize], vec![0; HALF_W]);
            let mut stream = Xof::shake256().with(b"pads").finish();
            for _ in 0..400 {
                assert!(pad(l, &mut stream, &mut v));
                v.iter().for_each(|&x| seen[usize::from(x)] += 1.0);
            }
            let (mean, cells) = (400.0 * HALF_W as f64 / seen.len() as f64, seen.len() as f64);
            let chi: f64 = seen.iter().map(|x| (x - mean).powi(2) / mean).sum();
            assert!((chi - cells).abs() < 5.0 * (2.0 * cells).sqrt());
            for byte in 0..=255u8 {
                let mut one = [0];
                let kept = u32::from(byte) < 256 / l * l;
                assert!(
                    digits(l, &[byte], &mut one) == kept
                        && u32::from(one[0]) == u32::from(byte) % l * u32::from(kept)
                );
            }
            assert!(!digits(l, &[0; HALF_W - 1], &mut v) && digits(l, &[0; HALF_W], &mut v));
        }
    }
}
