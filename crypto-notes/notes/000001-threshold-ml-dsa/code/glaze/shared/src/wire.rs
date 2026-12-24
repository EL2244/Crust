//! Reading and packing of messages.
use crate::Abort;
use crate::field::Fe;
use zeroize::Zeroize;

/// A place in a message, which refuses reads past the end.
pub struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    /// A reader at the start.
    pub fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b, at: 0 }
    }
    /// The next n bytes.
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Abort> {
        if self.b.len() - self.at < n {
            return Err(Abort::Malformed);
        }
        let s = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }
    /// The next N bytes.
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], Abort> {
        let mut a = [0u8; N];
        a.copy_from_slice(self.take(N)?);
        Ok(a)
    }
    /// A number in two bytes.
    pub fn number(&mut self) -> Result<usize, Abort> {
        Ok(u16::from_le_bytes(self.array::<2>()?) as usize)
    }
    /// A score or a masked coin: two bytes below 2^13.
    pub fn score(&mut self) -> Result<u16, Abort> {
        let x = self.number()?;
        if x >> crate::params::SCORE_BITS == 0 { Ok(x as u16) } else { Err(Abort::Malformed) }
    }
    /// A field value in 32 bytes.
    pub fn field(&mut self) -> Result<Fe, Abort> {
        match Fe::decode(&self.array::<32>()?) {
            Some(x) => Ok(x),
            None => Err(Abort::Malformed),
        }
    }
    /// Refuses bytes that are left.
    pub fn done(&self) -> Result<(), Abort> {
        if self.at == self.b.len() { Ok(()) } else { Err(Abort::Malformed) }
    }
}

/// Appends values below 2^bits, low bits first, and fills the last byte with zeros.
pub fn pack(values: &[u32], bits: u32, out: &mut Vec<u8>) {
    let (mut acc, mut n) = (0u64, 0u32);
    for i in 0..values.len() {
        acc |= (values[i] as u64) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
}

/// Reads count values of the given width, from bytes of exactly that length with zeros past the last value.
pub fn unpack(b: &[u8], bits: u32, count: usize) -> Result<Vec<u32>, Abort> {
    if b.len() != (count * bits as usize).div_ceil(8) {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(count);
    let (mut acc, mut n, mut at) = (0u64, 0u32, 0);
    for _ in 0..count {
        while n < bits {
            acc |= (b[at] as u64) << n;
            at += 1;
            n += 8;
        }
        out.push((acc & ((1 << bits) - 1)) as u32);
        acc >>= bits;
        n -= bits;
    }
    if acc == 0 { Ok(out) } else { Err(Abort::Malformed) }
}

/// Bytes of masked entries of these sizes, each in its size plus extra bits.
pub fn masked_len(sizes: &[u8], extra: u32) -> usize {
    let mut bits = 0;
    for i in 0..sizes.len() {
        bits += (sizes[i] as u32 + extra) as usize;
    }
    bits.div_ceil(8)
}

/// Whether each masked entry v lies in [-2^(b - 1), 2^(b - 1)) for its length b. It reads all, with no branch on one.
pub fn masked_fit(v: &[i128], sizes: &[u8], extra: u32) -> bool {
    let mut outside = 0u128;
    for i in 0..sizes.len() {
        let b = sizes[i] as u32 + extra;
        outside |= (v[i].wrapping_add(1 << (b - 1)) as u128) >> b;
    }
    outside == 0
}

/// Appends masked entries that fit, each as v + 2^(b - 1) in b bits, low bits first.
pub fn pack_masked(v: &[i128], sizes: &[u8], extra: u32, out: &mut Vec<u8>) {
    let (mut acc, mut n) = (0u128, 0u32);
    for i in 0..sizes.len() {
        let b = sizes[i] as u32 + extra;
        // At most 7 bits wait, and b is at most 120.
        acc |= (v[i].wrapping_add(1 << (b - 1)) as u128) << n;
        n += b;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
}

/// Reads masked entries of these sizes, from bytes of exactly that length with zeros past the last entry.
pub fn unpack_masked(bytes: &[u8], sizes: &[u8], extra: u32) -> Result<Vec<i128>, Abort> {
    if bytes.len() != masked_len(sizes, extra) {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(sizes.len());
    let (mut acc, mut n, mut at) = (0u128, 0u32, 0);
    for i in 0..sizes.len() {
        let b = sizes[i] as u32 + extra;
        while n < b {
            acc |= (bytes[at] as u128) << n;
            at += 1;
            n += 8;
        }
        out.push((acc & ((1 << b) - 1)) as i128 - (1 << (b - 1)));
        acc >>= b;
        n -= b;
    }
    if acc != 0 {
        out.zeroize();
        return Err(Abort::Malformed);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn masked_entries_fit_and_come_back() {
        let sizes = [0u8, 9, 57, 1, 36];
        let edge = |i: usize| 1i128 << (sizes[i] as u32 + 57 - 1);
        for sign in [-1, 1] {
            let v: Vec<i128> = (0..5).map(|i| if sign < 0 { -edge(i) } else { edge(i) - 1 }).collect();
            assert!(masked_fit(&v, &sizes, 57));
            let mut out = Vec::new();
            pack_masked(&v, &sizes, 57, &mut out);
            assert_eq!(unpack_masked(&out, &sizes, 57), Ok(v.clone()));
            *out.last_mut().unwrap() |= 0x80;
            assert!(unpack_masked(&out, &sizes, 57).is_err());
            for i in 0..5 {
                let mut past = v.clone();
                past[i] += sign;
                assert!(!masked_fit(&past, &sizes, 57));
            }
        }
    }
}
