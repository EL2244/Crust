//! Strings of bits in words, and vectors over B as five such strings. Bit k of a string is bit k mod 64 of word k / 64.
use crate::Abort;
use crate::dealt::gf;
use crate::dealt::gf::Lanes;
use crate::dealt::gf::SMALL;
use zeroize::Zeroize;

/// Zeros, or a refusal if the allocator refuses. A host that overcommits memory refuses nothing here.
pub fn room<T: Copy + Default>(count: usize) -> Result<Vec<T>, Abort> {
    let mut out = Vec::new();
    if out.try_reserve_exact(count).is_err() {
        return Err(Abort::Own);
    }
    out.resize(count, T::default());
    Ok(out)
}

/// The count low bits set, for a count up to 64.
#[inline(always)]
pub fn low(count: usize) -> u64 {
    if count < 64 { (1 << count) - 1 } else { u64::MAX }
}

/// The 64 bits from bit at on, with zeros past the end.
#[inline(always)]
pub fn word(s: &[u64], at: usize) -> u64 {
    let (i, shift) = (at / 64, at % 64);
    let first = if i < s.len() { s[i] >> shift } else { 0 };
    if shift != 0 && i + 1 < s.len() { first | s[i + 1] << (64 - shift) } else { first }
}

/// Adds the bits of x from bit at on. Those past the end are dropped.
#[inline(always)]
pub fn add(s: &mut [u64], at: usize, x: u64) {
    let (i, shift) = (at / 64, at % 64);
    if i < s.len() {
        s[i] ^= x << shift;
    }
    if shift != 0 && i + 1 < s.len() {
        s[i + 1] ^= x >> (64 - shift);
    }
}

/// Adds count bits of from, read from bit start on, to the bits of to from bit at on.
pub fn add_span(to: &mut [u64], at: usize, from: &[u64], start: usize, count: usize) {
    for i in 0..count.div_ceil(64) {
        add(to, at + 64 * i, word(from, start + 64 * i) & low(count - 64 * i));
    }
}

/// The first bits of a string as bytes.
pub fn put(s: &[u64], bits: usize, out: &mut Vec<u8>) {
    for i in 0..bits.div_ceil(8) {
        out.push((s[i / 8] >> (8 * (i % 8))) as u8);
    }
}

/// A string from bytes that hold exactly this many bits, with zeros after them.
pub fn take(bytes: &[u8], bits: usize) -> Result<Vec<u64>, Abort> {
    if bytes.len() != bits.div_ceil(8) || (!bits.is_multiple_of(8) && bytes[bits / 8] >> (bits % 8) != 0) {
        return Err(Abort::Malformed);
    }
    let mut out = vec![0u64; bits.div_ceil(64)];
    for i in 0..bytes.len() {
        out[i / 8] |= (bytes[i] as u64) << (8 * (i % 8));
    }
    Ok(out)
}

/// Elements of B: plane c holds bit c of each. Bits past the last element mean nothing.
pub struct Wire(pub Vec<u64>);

impl Drop for Wire {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Wire {
    /// Zero, on this many words to a plane.
    pub fn zero(words: usize) -> Wire {
        Wire(vec![0; SMALL * words])
    }

    /// One.
    pub fn one(words: usize) -> Wire {
        let mut out = Wire::zero(words);
        out.0[..words].fill(u64::MAX);
        out
    }

    /// Words of a plane.
    pub fn words(&self) -> usize {
        self.0.len() / SMALL
    }

    /// Plane c.
    pub fn plane(&self, c: usize) -> &[u64] {
        let w = self.words();
        &self.0[c * w..(c + 1) * w]
    }

    /// Adds count elements of x, from number start on, to those from number at on.
    pub fn add_span(&mut self, at: usize, x: &Wire, start: usize, count: usize) {
        let w = self.words();
        for c in 0..SMALL {
            add_span(&mut self.0[c * w..(c + 1) * w], at, x.plane(c), start, count);
        }
    }

    /// The count elements from number start on.
    pub fn span(&self, start: usize, count: usize) -> Wire {
        let mut out = Wire::zero(count.div_ceil(64));
        out.add_span(0, self, start, count);
        out
    }

    /// The 64 elements of word i.
    #[inline(always)]
    pub fn lanes(&self, i: usize) -> Lanes {
        let w = self.words();
        [self.0[i], self.0[w + i], self.0[2 * w + i], self.0[3 * w + i], self.0[4 * w + i]]
    }

    /// Adds 64 elements to word i.
    #[inline(always)]
    pub fn add_lanes(&mut self, i: usize, x: &Lanes) {
        let w = self.words();
        for c in 0..SMALL {
            self.0[c * w + i] ^= x[c];
        }
    }

    /// Element number k.
    pub fn at(&self, k: usize) -> u8 {
        let (x, mut out) = (self.lanes(k / 64), 0);
        for c in 0..SMALL {
            out |= ((x[c] >> (k % 64)) as u8 & 1) << c;
        }
        out
    }

    /// A copy.
    pub fn copy(&self) -> Wire {
        Wire(self.0.clone())
    }

    /// Adds a wire.
    pub fn add(&mut self, x: &Wire) {
        for i in 0..self.0.len() {
            self.0[i] ^= x.0[i];
        }
    }

    /// The sum with a wire.
    pub fn plus(&self, x: &Wire) -> Wire {
        let mut out = self.copy();
        out.add(x);
        out
    }

    /// Adds public bits, one for each element.
    pub fn add_bits(&mut self, bits: &[u64]) {
        for i in 0..bits.len() {
            self.0[i] ^= bits[i];
        }
    }

    /// Adds x where the public bit is zero.
    pub fn add_unless(&mut self, x: &Wire, bits: &[u64]) {
        let w = self.words();
        for c in 0..SMALL {
            for i in 0..w {
                self.0[c * w + i] ^= x.0[c * w + i] & !bits[i];
            }
        }
    }

    /// Adds the product of two wires.
    pub fn add_product(&mut self, x: &Wire, y: &Wire) {
        for i in 0..self.words() {
            self.add_lanes(i, &gf::times(&x.lanes(i), &y.lanes(i)));
        }
    }

    /// Adds a times x.
    pub fn add_scaled(&mut self, x: &Wire, a: u8) {
        for i in 0..self.words() {
            self.add_lanes(i, &gf::scale(&x.lanes(i), a));
        }
    }

    /// Bit 0 of the product with a public element, for each element.
    pub fn bit_times(&self, a: u8) -> Vec<u64> {
        let mut out = vec![0u64; self.words()];
        for i in 0..out.len() {
            out[i] = gf::scale(&self.lanes(i), a)[0];
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn memory_that_is_refused_gives_a_refusal() {
        assert_eq!(room::<u64>(usize::MAX / 16).err(), Some(Abort::Own));
        assert_eq!(room::<u64>(3), Ok(vec![0; 3]));
    }
}
