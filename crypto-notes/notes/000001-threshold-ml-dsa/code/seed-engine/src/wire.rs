//! Byte forms. A part of a message fills whole bytes, and the bits past its last value are zero.
use crate::Abort;
use crate::fq::DEGREE;
use crate::fq::F;
use mldsa::Q;

/// Bytes of count values of this many bits.
pub fn bytes(count: usize, bits: usize) -> usize {
    (count * bits).div_ceil(8)
}

/// Appends the first count bits of some words, whose later bits are zero.
pub fn put_bits(out: &mut Vec<u8>, words: &[u64], count: usize) {
    for i in 0..count / 64 {
        out.extend_from_slice(&words[i].to_le_bytes());
    }
    for i in 8 * (count / 64)..count.div_ceil(8) {
        out.push((words[i / 8] >> (8 * (i % 8))) as u8);
    }
}

/// The words of count bits, from exactly their bytes.
pub fn take_bits(b: &[u8], count: usize) -> Result<Vec<u64>, Abort> {
    if b.len() != count.div_ceil(8) || (!count.is_multiple_of(8) && b[count / 8] >> (count % 8) != 0) {
        return Err(Abort::Malformed);
    }
    let mut out = vec![0u64; count.div_ceil(64)];
    for i in 0..b.len() / 8 {
        out[i] = crate::lanes::word(b, i);
    }
    for i in 8 * (b.len() / 8)..b.len() {
        out[i / 8] |= (b[i] as u64) << (8 * (i % 8));
    }
    Ok(out)
}

/// Appends values under 2^bits, for bits up to 32, the first in the lowest bits.
pub fn put_values(out: &mut Vec<u8>, values: &[u32], bits: usize) {
    let (mut held, mut have) = (0u64, 0);
    for i in 0..values.len() {
        held |= (values[i] as u64) << have;
        have += bits;
        while have >= 8 {
            out.push(held as u8);
            held >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(held as u8);
    }
}

/// count values of this many bits, from exactly their bytes.
pub fn take_values(b: &[u8], count: usize, bits: usize) -> Result<Vec<u32>, Abort> {
    if b.len() != bytes(count, bits) {
        return Err(Abort::Malformed);
    }
    let (mut out, mut held, mut have, mut at) = (Vec::with_capacity(count), 0u64, 0, 0);
    for _ in 0..count {
        while have < bits {
            held |= (b[at] as u64) << have;
            at += 1;
            have += 8;
        }
        out.push((held & ((1 << bits) - 1)) as u32);
        held >>= bits;
        have -= bits;
    }
    if held != 0 { Err(Abort::Malformed) } else { Ok(out) }
}

/// count residues of 23 bits, each under q. The values are public.
pub fn take_residues(b: &[u8], count: usize) -> Result<Vec<u32>, Abort> {
    let out = take_values(b, count, 23)?;
    let mut over = false;
    for i in 0..count {
        over |= out[i] >= Q;
    }
    if over { Err(Abort::Malformed) } else { Ok(out) }
}

/// Appends the 32 bytes of an element of F.
pub fn put_f(out: &mut Vec<u8>, x: &F) {
    put_values(out, &x.0, 23);
}

/// The element of exactly 32 bytes.
pub fn take_f(b: &[u8]) -> Result<F, Abort> {
    let (values, mut out) = (take_residues(b, DEGREE)?, F::ZERO);
    out.0.copy_from_slice(&values);
    Ok(out)
}

/// Appends residues, or the coefficients of elements of F, eleven to an element.
pub fn put_ring(out: &mut Vec<u8>, values: &[u32], whole: bool) {
    if !whole {
        return put_values(out, values, 23);
    }
    for i in 0..values.len() / DEGREE {
        put_values(out, &values[DEGREE * i..DEGREE * (i + 1)], 23);
    }
}

/// count residues, or the coefficients of count elements of F, from exactly their bytes.
pub fn take_ring(b: &[u8], whole: bool, count: usize) -> Result<Vec<u32>, Abort> {
    if !whole {
        return take_residues(b, count);
    }
    if b.len() != 32 * count {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(DEGREE * count);
    for i in 0..count {
        out.extend_from_slice(&take_residues(&b[32 * i..32 * (i + 1)], DEGREE)?);
    }
    Ok(out)
}

/// Appends values of up to 56 bits, of which only the low ones count.
pub fn put_wide(out: &mut Vec<u8>, values: &[u64], bits: usize) {
    let (mut held, mut have) = (0u64, 0);
    out.reserve(bytes(values.len(), bits));
    for i in 0..values.len() {
        held |= (values[i] & ((1 << bits) - 1)) << have;
        have += bits;
        while have >= 8 {
            out.push(held as u8);
            held >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(held as u8);
    }
}

/// Adds to x the values of up to 56 bits that the bytes hold, or subtracts them. Bits past the last value are not read.
pub fn add_wide(x: &mut [u64], b: &[u8], bits: usize, add: bool) {
    let (mut held, mut have, mut at, sign) = (0u64, 0, 0, if add { 1 } else { u64::MAX });
    for i in 0..x.len() {
        while have < bits {
            held |= (b[at] as u64) << have;
            have += 8;
            at += 1;
        }
        x[i] = x[i].wrapping_add((held & ((1 << bits) - 1)).wrapping_mul(sign));
        held >>= bits;
        have -= bits;
    }
}

/// Values of up to 56 bits from exactly their bytes.
pub fn take_wide(b: &[u8], count: usize, bits: usize) -> Result<Vec<u64>, Abort> {
    if b.len() != bytes(count, bits) {
        return Err(Abort::Malformed);
    }
    let (mut out, mut held, mut have, mut at) = (Vec::with_capacity(count), 0u64, 0, 0);
    for _ in 0..count {
        while have < bits {
            held |= (b[at] as u64) << have;
            have += 8;
            at += 1;
        }
        out.push(held & ((1 << bits) - 1));
        held >>= bits;
        have -= bits;
    }
    if held == 0 { Ok(out) } else { Err(Abort::Malformed) }
}

/// Copies len bits from bit from of source to bit to of target, whose bits there are zero.
pub fn copy_bits(target: &mut [u64], to: usize, source: &[u64], from: usize, len: usize) {
    let mut done = 0;
    if from.is_multiple_of(64) && to.is_multiple_of(64) {
        done = len - len % 64;
        target[to / 64..(to + done) / 64].copy_from_slice(&source[from / 64..(from + done) / 64]);
    }
    while done < len {
        let (a, b) = (from + done, to + done);
        let room = 64 - b % 64;
        let take = if len - done < room { len - done } else { room };
        let mut x = source[a / 64] >> (a % 64);
        if a % 64 + take > 64 {
            x |= source[a / 64 + 1] << (64 - a % 64);
        }
        if take < 64 {
            x &= (1 << take) - 1;
        }
        target[b / 64] |= x << (b % 64);
        done += take;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fill_bits_lengths_and_ranges_are_tested() {
        let (mut cells, mut whole) = (Vec::new(), Vec::new());
        put_values(&mut cells, &[1000, 3, 77], 10);
        put_f(&mut whole, &F([Q - 1; DEGREE]));
        assert!(
            take_values(&cells, 3, 10) == Ok(vec![1000, 3, 77]) && take_f(&whole) == Ok(F([Q - 1; DEGREE]))
        );
        assert!(take_ring(&whole, true, 1).is_ok() && take_residues(&[0, 0xe0, 0x7f], 1) == Ok(vec![Q - 1]));
        (cells[3], whole[31]) = (cells[3] | 0x40, whole[31] | 0x20);
        assert!(take_values(&cells, 3, 10).is_err() && take_f(&whole).is_err());
        assert!(take_ring(&whole, true, 1).is_err() && take_ring(&whole[1..], true, 1).is_err());
        assert!(take_residues(&[0, 0, 0x80], 1).is_err() && take_residues(&[1, 0xe0, 0x7f], 1).is_err());
        assert!(take_bits(&[7], 3).is_ok() && take_bits(&[8], 3).is_err() && take_bits(&[7, 0], 3).is_err());
    }
}
