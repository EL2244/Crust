//! A reader for incoming bytes, and packed vectors.
use crate::Abort;
use mldsa::Poly;
use mldsa::Q;
use mldsa::encode;

/// A cursor on incoming bytes, with the refusal that it gives if they do not fit.
pub(crate) struct Reader {
    at: usize,
    refusal: Abort,
}

impl Reader {
    pub(crate) fn new(refusal: Abort) -> Self {
        Self { at: 0, refusal }
    }
    /// The next n bytes of b.
    pub(crate) fn take<'a>(&mut self, b: &'a [u8], n: usize) -> Result<&'a [u8], Abort> {
        if n > b.len() - self.at {
            return Err(self.refusal);
        }
        self.at += n;
        Ok(&b[self.at - n..self.at])
    }
    /// Refuses bytes that are left over.
    pub(crate) fn done(&self, b: &[u8]) -> Result<(), Abort> {
        if self.at == b.len() { Ok(()) } else { Err(self.refusal) }
    }
}

/// The count polynomials with which b starts, at bits bits a value.
pub(crate) fn take(b: &[u8], bits: u32, count: usize) -> Vec<Poly> {
    let mut out = vec![[0; 256]; count];
    for l in 0..count {
        out[l] = encode::unpack(b, 32 * bits as usize * l, bits);
    }
    out
}

/// Writes values below 2^bits into out from place at on.
pub(crate) fn put(v: &[Poly], bits: u32, out: &mut [u8], at: usize) {
    for l in 0..v.len() {
        encode::pack(&v[l], bits, out, at + 32 * bits as usize * l);
    }
}

fn below_poly(p: &Poly) -> bool {
    let mut all = true;
    for i in 0..256 {
        all &= p[i] < Q;
    }
    all
}

/// Whether each of these public values is below q.
pub(crate) fn below_q(v: &[Poly]) -> bool {
    let mut all = true;
    for l in 0..v.len() {
        all &= below_poly(&v[l]);
    }
    all
}

/// One bit for each value, which is 0 or 1.
pub(crate) fn put_bits(bits: &[u8]) -> Vec<u8> {
    let mut out = vec![0; bits.len().div_ceil(8)];
    for k in 0..bits.len() {
        out[k / 8] |= bits[k] << (k % 8);
    }
    out
}

/// The count bits of b, if it has their length and its spare bits are zero.
pub(crate) fn take_bits(b: &[u8], count: usize) -> Option<Vec<u8>> {
    if b.len() != count.div_ceil(8) {
        return None;
    }
    let mut out = vec![0; count];
    for k in 0..count {
        out[k] = (b[k / 8] >> (k % 8)) & 1;
    }
    if put_bits(&out)[..] == *b { Some(out) } else { None }
}
