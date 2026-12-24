//! Packed vectors, and a reader for incoming bytes that refuses any other length. Only the decoders branch on a value,
//! and they take public values.
use crate::Abort;
use crate::Party;
use crate::arith::zeros;
use crate::fips::Poly;
use crate::fips::Q;
use crate::wipe::same;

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
    /// count polynomials mod q at 23 bits a value, each value below q.
    pub(crate) fn mod_q(&mut self, b: &[u8], count: usize) -> Result<Vec<Poly>, Abort> {
        let at = self.skip(b, 736 * count)?;
        let v = take(&b[at..at + 736 * count], 23, count);
        if below(&v, Q) { Ok(v) } else { Err(self.refusal) }
    }
    /// A list of count values at bits bits each (1 or 2), whose spare bits must be zero.
    pub(crate) fn codes(&mut self, b: &[u8], bits: usize, count: usize) -> Result<Vec<u8>, Abort> {
        let list = self.take(b, (bits * count).div_ceil(8))?;
        let mut out = Vec::new();
        for k in 0..count {
            out.push((list[bits * k / 8] >> (bits * k % 8)) & ((1 << bits) - 1));
        }
        if same(&put_codes(&out, bits), &list) { Ok(out) } else { Err(self.refusal) }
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

/// The refusal of a value of signer j. An empty value stands for silence, and names nobody.
pub(crate) fn sender(j: Party, value: &[u8]) -> Abort {
    if value.is_empty() { Abort::Nobody } else { Abort::Party(j) }
}
/// The refusal e of the values of all signers, or that of nobody if a value is empty.
pub(crate) fn excused(e: Abort, values: &[Vec<u8>]) -> Abort {
    let mut silent = false;
    for m in 0..values.len() {
        silent |= values[m].is_empty();
    }
    if silent { Abort::Nobody } else { e }
}
/// The result of a test on the values of all signers, with its refusal excused.
pub(crate) fn heard<T>(r: Result<T, Abort>, values: &[Vec<u8>]) -> Result<T, Abort> {
    match r {
        Ok(x) => Ok(x),
        Err(e) => Err(excused(e, values)),
    }
}

fn take_poly(b: &[u8], bits: u32) -> Poly {
    let (mut acc, mut n, mut at) = (0u64, 0u32, 0usize);
    let mut o = [0i32; 256];
    for i in 0..256 {
        if n < bits {
            acc |= (u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]]) as u64) << n;
            at += 4;
            n += 32;
        }
        o[i] = (acc & ((1u64 << bits) - 1)) as i32;
        acc >>= bits;
        n -= bits;
    }
    o
}

/// The count polynomials with which b starts, at bits bits a value, at most 25.
pub(crate) fn take(b: &[u8], bits: u32, count: usize) -> Vec<Poly> {
    let (mut o, len) = (zeros(count), 32 * bits as usize);
    for l in 0..count {
        o[l] = take_poly(&b[len * l..len * (l + 1)], bits);
    }
    o
}

fn put_poly(out: &mut Vec<u8>, p: &Poly, bits: u32) {
    let (mut acc, mut n) = (0u64, 0u32);
    for i in 0..256 {
        acc |= (p[i] as u64 & ((1u64 << bits) - 1)) << n;
        n += bits;
        if n >= 32 {
            out.extend_from_slice(&(acc as u32).to_le_bytes());
            acc >>= 32;
            n -= 32;
        }
    }
}

/// Appends the low bits bits of each value. While the values are secret, out must have the room already, so that
/// growing leaves no copy behind.
pub(crate) fn put(out: &mut Vec<u8>, v: &[Poly], bits: u32) {
    for l in 0..v.len() {
        put_poly(out, &v[l], bits);
    }
}

fn below_poly(p: &Poly, bound: i32) -> bool {
    let mut all = true;
    for i in 0..256 {
        all &= p[i] < bound;
    }
    all
}

/// Whether each of these public values is below the bound.
pub(crate) fn below(v: &[Poly], bound: i32) -> bool {
    let mut all = true;
    for l in 0..v.len() {
        all &= below_poly(&v[l], bound);
    }
    all
}

/// The list of these values at bits bits each.
pub(crate) fn put_codes(codes: &[u8], bits: usize) -> Vec<u8> {
    let mut out = vec![0; (bits * codes.len()).div_ceil(8)];
    for k in 0..codes.len() {
        out[bits * k / 8] |= codes[k] << (bits * k % 8);
    }
    out
}

fn wrap_poly(sign: i32, x: &Poly, bits: u32, acc: &mut Poly) {
    for i in 0..256 {
        acc[i] = acc[i].wrapping_add(sign.wrapping_mul(x[i])) & ((1 << bits) - 1);
    }
}

/// Adds sign times x to acc mod 2^bits.
pub(crate) fn add_wrapped(sign: i32, x: &[Poly], bits: u32, acc: &mut [Poly]) {
    for l in 0..x.len() {
        wrap_poly(sign, &x[l], bits, &mut acc[l]);
    }
}
