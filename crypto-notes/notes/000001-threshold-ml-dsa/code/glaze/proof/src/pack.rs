//! The bit stream of a proof: field elements take 44 bits, and bytes 8, with no padding between them.

use crate::field::{BITS, Fp};
use crate::hash::Digest;

/// Writes values to a bit stream, lowest bits first.
#[derive(Default)]
pub struct Writer {
    out: Vec<u8>,
    acc: u128,
    held: u32,
}

impl Writer {
    /// An empty stream.
    pub fn new() -> Writer {
        Writer::default()
    }

    /// Appends the low n bits of v, for n up to 64.
    pub fn bits(&mut self, v: u64, n: u32) {
        let v = if n == 64 { v } else { v & ((1u64 << n) - 1) };
        self.acc |= (v as u128) << self.held;
        self.held += n;
        while self.held >= 8 {
            self.out.push(self.acc as u8);
            self.acc >>= 8;
            self.held -= 8;
        }
    }

    /// Appends a field element.
    pub fn fp(&mut self, x: Fp) {
        self.bits(x.to_u64(), BITS);
    }

    /// Appends field elements.
    pub fn fps(&mut self, v: &[Fp]) {
        for i in 0..v.len() {
            self.fp(v[i]);
        }
    }

    /// Appends rows of field elements.
    pub fn rows(&mut self, v: &[Vec<Fp>]) {
        for i in 0..v.len() {
            self.fps(&v[i]);
        }
    }

    /// Appends bytes.
    pub fn bytes(&mut self, b: &[u8]) {
        for i in 0..b.len() {
            self.bits(b[i] as u64, 8);
        }
    }

    /// The stream, with its last byte filled by zero bits.
    pub fn finish(mut self) -> Vec<u8> {
        if self.held > 0 {
            self.out.push(self.acc as u8);
        }
        self.out
    }
}

/// Reads a bit stream. A read past the end, or an element at or above P, marks the stream as malformed, and later
/// reads give zeros.
pub struct Reader<'a> {
    b: &'a [u8],
    at: usize,
    ok: bool,
}

impl<'a> Reader<'a> {
    /// A reader of bytes.
    pub fn new(b: &'a [u8]) -> Reader<'a> {
        Reader { b, at: 0, ok: true }
    }

    /// The next n bits, for n up to 64.
    pub fn bits(&mut self, n: u32) -> u64 {
        let n = n as usize;
        if !self.ok || self.at + n > 8 * self.b.len() {
            self.ok = false;
            return 0;
        }
        let mut v = 0u64;
        for i in 0..n {
            let p = self.at + i;
            let bit = (self.b[p / 8] >> (p % 8)) & 1;
            v |= (bit as u64) << i;
        }
        self.at += n;
        v
    }

    /// The next field element.
    pub fn fp(&mut self) -> Fp {
        let v = self.bits(BITS);
        match Fp::from_canonical(v) {
            Some(x) => x,
            None => {
                self.ok = false;
                Fp::ZERO
            }
        }
    }

    /// The next n field elements.
    pub fn fps(&mut self, n: usize) -> Vec<Fp> {
        let mut v = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            v.push(self.fp());
        }
        v
    }

    /// The next rows of n field elements.
    pub fn rows(&mut self, rows: usize, n: usize) -> Vec<Vec<Fp>> {
        let mut v = Vec::with_capacity(rows.min(1 << 16));
        for _ in 0..rows {
            v.push(self.fps(n));
        }
        v
    }

    /// The next n bytes.
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        let mut v = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            v.push(self.bits(8) as u8);
        }
        v
    }

    /// The next digest of out bytes.
    pub fn digest(&mut self, out: usize) -> Digest {
        let mut d = [0u8; 64];
        for i in 0..out {
            d[i] = self.bits(8) as u8;
        }
        d
    }

    /// The next n digests of out bytes.
    pub fn digests(&mut self, n: usize, out: usize) -> Vec<Digest> {
        let mut v = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            v.push(self.digest(out));
        }
        v
    }

    /// True if every read was in range and the stream ends here, with zero bits in its last byte.
    pub fn end(&mut self) -> bool {
        if !self.ok || self.at.div_ceil(8) != self.b.len() {
            return false;
        }
        let rest = 8 * self.b.len() - self.at;
        let rest = rest as u32;
        self.bits(rest) == 0 && self.ok
    }
}

/// Bytes for n field elements.
pub fn fp_bytes(n: usize) -> usize {
    (n * BITS as usize).div_ceil(8)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        let mut w = Writer::new();
        let xs: Vec<Fp> = (0..9u64).map(|i| Fp::new(i * 1_234_567_891)).collect();
        w.fps(&xs);
        w.bytes(&[1, 2, 3]);
        w.bits(5, 3);
        let b = w.finish();
        let mut r = Reader::new(&b);
        assert_eq!(r.fps(9), xs);
        assert_eq!(r.bytes(3), vec![1, 2, 3]);
        assert_eq!(r.bits(3), 5);
        assert!(r.end());
        let mut longer = b.clone();
        longer.push(0);
        let mut r = Reader::new(&longer);
        r.fps(9);
        r.bytes(3);
        r.bits(3);
        assert!(!r.end());
    }
}
