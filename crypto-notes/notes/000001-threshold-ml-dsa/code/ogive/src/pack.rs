//! A reader for incoming bytes that refuses any other length, and strings of bits.
use crate::Abort;
use crate::wipe::Wiped;

/// A cursor on incoming bytes, with the refusal that it gives if they do not fit.
pub(crate) struct Reader {
    at: usize,
    refusal: Abort,
}
impl Reader {
    pub(crate) fn new(refusal: Abort) -> Self {
        Self { at: 0, refusal }
    }
    /// Passes the next n bytes of b, and gives the place of the first.
    pub(crate) fn skip(&mut self, b: &[u8], n: usize) -> Result<usize, Abort> {
        if n > b.len() - self.at {
            return Err(self.refusal);
        }
        self.at += n;
        Ok(self.at - n)
    }
    /// The next n bytes of b.
    pub(crate) fn take(&mut self, b: &[u8], n: usize) -> Result<Vec<u8>, Abort> {
        let at = self.skip(b, n)?;
        Ok(b[at..at + n].to_vec())
    }
    pub(crate) fn array<const N: usize>(&mut self, b: &[u8]) -> Result<[u8; N], Abort> {
        let at = self.skip(b, N)?;
        let mut out = [0; N];
        out.copy_from_slice(&b[at..at + N]);
        Ok(out)
    }
    pub(crate) fn byte(&mut self, b: &[u8]) -> Result<u8, Abort> {
        let at = self.skip(b, 1)?;
        Ok(b[at])
    }
    pub(crate) fn word(&mut self, b: &[u8]) -> Result<u16, Abort> {
        Ok(u16::from_le_bytes(self.array(b)?))
    }
    /// All that is left.
    pub(crate) fn rest(&mut self, b: &[u8]) -> Result<Vec<u8>, Abort> {
        self.take(b, b.len() - self.at)
    }
    /// Refuses bytes that are left over.
    pub(crate) fn done(&self, b: &[u8]) -> Result<(), Abort> {
        if self.at == b.len() { Ok(()) } else { Err(self.refusal) }
    }
}

/// a, then b.
pub(crate) fn join(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// A string of bits of a fixed length, written from the lowest bit of its first byte on. Widths are public.
pub(crate) struct Bits {
    pub bytes: Wiped<Vec<u8>>,
    at: usize,
}
impl Bits {
    /// Room for count bits.
    pub(crate) fn new(count: usize) -> Self {
        Self { bytes: Wiped::new(vec![0; count.div_ceil(8)]), at: 0 }
    }
    /// Appends the low width bits of x, for a width up to 64.
    pub(crate) fn put(&mut self, x: u64, width: usize) {
        let (mut left, mut x) = (width, x);
        while left > 0 {
            let used = self.at % 8;
            let step = left.min(8 - used);
            self.bytes.0[self.at / 8] |= ((x & ((1 << step) - 1)) as u8) << used;
            x >>= step;
            self.at += step;
            left -= step;
        }
    }
}
/// The width bits of b from bit at on, for a width up to 64.
pub(crate) fn bits_at(b: &[u8], at: usize, width: usize) -> u64 {
    let (mut done, mut x) = (0, 0u64);
    while done < width {
        let used = (at + done) % 8;
        let step = (width - done).min(8 - used);
        x |= (u64::from(b[(at + done) / 8] >> used) & ((1 << step) - 1)) << done;
        done += step;
    }
    x
}
/// Whether b has the length of count bits, with zeros in the unused bits of its last byte.
pub(crate) fn holds_bits(b: &[u8], count: usize) -> bool {
    b.len() == count.div_ceil(8) && (count % 8 == 0 || b[count / 8] >> (count % 8) == 0)
}
