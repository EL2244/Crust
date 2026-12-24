//! Messages as bytes: field elements in 23 bits each, lists with a length of four bytes, and checked reads that
//! refuse any input they were not written for.
use crate::field::Q;
use alloc::vec::Vec;

/// Why a party or the coordinator refused its input or stopped a batch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// A message is too short, too long, or holds a value at or above q.
    Malformed,
    /// A message came at a step that does not take it.
    Step,
    /// A MAC or an echo disagrees: some party or the coordinator sent different data to different helpers.
    Echo,
    /// Opened points do not lie on one polynomial of the claimed degree.
    Fit,
    /// The batch check found a false relation.
    Check,
    /// A rule of a task, a hand-off or a round is broken (repeats, counts, a spent attempt).
    Rule,
    /// A coin fell on an interpolation node.
    Coin,
    /// A signer gave out no such nonce, or has used it.
    Nonce,
    /// The coordinator names another message, or an attempt of other signers, than the signer's caller approved.
    Message,
    /// The test fails on the claimed values, so the attempt ends without its third message.
    Failed,
    /// The opened values give no signature.
    Signature,
}

/// Writes lists of field elements and bytes.
pub struct Writer {
    out: Vec<u8>,
}

impl Default for Writer {
    fn default() -> Self {
        Writer::new()
    }
}

impl Writer {
    /// An empty message.
    pub fn new() -> Writer {
        Writer { out: Vec::new() }
    }

    /// A length or index in four bytes.
    pub fn number(&mut self, n: usize) {
        self.out.extend_from_slice(&(n as u32).to_le_bytes());
    }

    /// Bytes as they are.
    pub fn bytes(&mut self, b: &[u8]) {
        self.out.extend_from_slice(b);
    }

    /// A list of field elements: its length, then 23 bits for each, low bits first.
    pub fn values(&mut self, v: &[u32]) {
        self.number(v.len());
        let mut acc: u64 = 0;
        let mut bits = 0;
        for i in 0..v.len() {
            acc |= (v[i] as u64) << bits;
            bits += 23;
            while bits >= 8 {
                self.out.push(acc as u8);
                acc >>= 8;
                bits -= 8;
            }
        }
        if bits > 0 {
            self.out.push(acc as u8);
        }
    }

    /// The bytes written.
    pub fn finish(self) -> Vec<u8> {
        self.out
    }
}

/// Whether two byte strings are equal. Every byte is read before the verdict, which alone becomes public, so that a
/// comparison of MACs shows no place where they differ.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut differ = 0u8;
    for i in 0..a.len() {
        differ |= a[i] ^ b[i];
    }
    ct::open(differ == 0)
}

/// n field elements from their 23-bit form in (23 n + 7) / 8 bytes, or a refusal if one is q or above or a padding bit
/// is set, so that each list has one form. Each value takes two bytes, and a third while fewer than 23 bits are
/// held.
fn unpack(b: &[u8], n: usize) -> Result<Vec<u32>, Abort> {
    let mut out = Vec::with_capacity(n);
    let mut acc: u64 = 0;
    let mut bits = 0;
    let mut at = 0;
    let mut ok = true;
    for _ in 0..n {
        acc |= (b[at] as u64) << bits;
        acc |= (b[at + 1] as u64) << (bits + 8);
        at += 2;
        bits += 16;
        if bits < 23 {
            acc |= (b[at] as u64) << bits;
            at += 1;
            bits += 8;
        }
        let v = (acc & 0x7f_ffff) as u32;
        acc >>= 23;
        bits -= 23;
        if v >= Q {
            ok = false;
        }
        out.push(v);
    }
    if acc != 0 || !ok {
        return Err(Abort::Malformed);
    }
    Ok(out)
}

/// Reads a message in the order it was written.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    /// A reader at the start of the message.
    pub fn new(bytes: &'a [u8]) -> Reader<'a> {
        Reader { bytes, at: 0 }
    }

    /// A number of four bytes, at most limit.
    pub fn number(&mut self, limit: usize) -> Result<usize, Abort> {
        if self.at + 4 > self.bytes.len() {
            return Err(Abort::Malformed);
        }
        let mut b = [0u8; 4];
        b.copy_from_slice(&self.bytes[self.at..self.at + 4]);
        self.at += 4;
        let n = u32::from_le_bytes(b) as usize;
        if n > limit { Err(Abort::Malformed) } else { Ok(n) }
    }

    /// n bytes.
    pub fn bytes(&mut self, n: usize) -> Result<&'a [u8], Abort> {
        // A length read from a message may be near the top of usize: the sum is checked, not wrapped.
        if n > self.bytes.len() - self.at {
            return Err(Abort::Malformed);
        }
        let out = &self.bytes[self.at..self.at + n];
        self.at += n;
        Ok(out)
    }

    /// A digest of 64 bytes.
    pub fn digest(&mut self) -> Result<crate::hash::Digest, Abort> {
        let b = self.bytes(64)?;
        let mut out = [0u8; 64];
        out.copy_from_slice(b);
        Ok(out)
    }

    /// A MAC or a seed of 32 bytes.
    pub fn short(&mut self) -> Result<[u8; 32], Abort> {
        let b = self.bytes(32)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(b);
        Ok(out)
    }

    /// A list of exactly n field elements.
    pub fn values(&mut self, n: usize) -> Result<Vec<u32>, Abort> {
        let len = self.number(n)?;
        if len != n {
            return Err(Abort::Malformed);
        }
        let size = (23 * n).div_ceil(8);
        let b = self.bytes(size)?;
        unpack(b, n)
    }

    /// A list of field elements whose length the message gives, at most limit.
    pub fn list(&mut self, limit: usize) -> Result<Vec<u32>, Abort> {
        let save = self.at;
        let n = self.number(limit)?;
        self.at = save;
        self.values(n)
    }

    /// Succeeds if the whole message was read.
    pub fn end(&self) -> Result<(), Abort> {
        if self.at == self.bytes.len() { Ok(()) } else { Err(Abort::Malformed) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_round_trip_and_refuse_bad_forms() {
        let v = [0u32, 1, Q - 1, 4190208, 77];
        let mut w = Writer::new();
        w.values(&v);
        w.number(9);
        let bytes = w.finish();
        let mut r = Reader::new(&bytes);
        assert_eq!(r.values(5).unwrap(), v.to_vec());
        assert_eq!(r.number(9).unwrap(), 9);
        assert!(r.end().is_ok());
        assert_eq!(Reader::new(&bytes).values(4), Err(Abort::Malformed));
        let mut high = bytes.clone();
        high[4 + 5] |= 0x7f;
        high[4 + 6] |= 0x3f;
        assert_eq!(Reader::new(&high).values(5), Err(Abort::Malformed));
        assert_eq!(Reader::new(&bytes[..10]).values(5), Err(Abort::Malformed));
    }

    // A list has one form: each padding bit after the last value is refused, at each of the seven widths of padding.
    #[test]
    fn a_padding_bit_is_refused() {
        for n in 1..8 {
            let v = alloc::vec![77u32; n];
            let mut w = Writer::new();
            w.values(&v);
            let bytes = w.finish();
            let (last, used) = (bytes.len() - 1, (23 * n) % 8);
            for bit in used..8 {
                let mut padded = bytes.clone();
                padded[last] |= 1 << bit;
                assert_eq!(Reader::new(&padded).values(n), Err(Abort::Malformed), "{n} values, bit {bit}");
            }
            // The twins: the list as written, and the bit just below the padding, which is the last value's top bit.
            assert_eq!(Reader::new(&bytes).values(n), Ok(v.clone()));
            let mut top = bytes.clone();
            top[last] |= 1 << (used - 1);
            let mut want = v.clone();
            want[n - 1] += 1 << 22;
            assert_eq!(Reader::new(&top).values(n), Ok(want));
        }
    }

    // The edge of the range: q itself fits 23 bits and is refused at each place, and q - 1 is read.
    #[test]
    fn a_value_of_exactly_q_is_refused() {
        for at in 0..3 {
            for (value, taken) in [(Q, false), (Q - 1, true)] {
                let mut v = alloc::vec![5u32; 3];
                v[at] = value;
                let mut w = Writer::new();
                w.values(&v);
                let bytes = w.finish();
                let want = if taken { Ok(v) } else { Err(Abort::Malformed) };
                assert_eq!(Reader::new(&bytes).values(3), want, "{value} at place {at}");
            }
        }
    }
}
