//! The extension field (Table 6). An element is a `u16` whose bytes are its encoding.
//!
//! Running time does not depend on the elements.

/// The extension of GF(16) in which the proof is computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    /// The AES field.
    Gf256,
    /// `GF(256)[v] / (v^2 + v + x^5)`.
    Gf65536,
}

impl tf_core::guard::Spare for Field {}

/// The element of GF(16) in the low four bits of `nibble`, as an element of either extension. The
/// powers of the generator of GF(16) map to 1, 0xe0, 0x5d and 0xb0.
#[inline]
pub const fn embed(nibble: u8) -> u16 {
    let n = nibble as u16;
    ((n ^ n >> 2) & 1)
        | (n & 4)
        | (n << 1 & 8)
        | ((n << 1 ^ n << 2) & 16)
        | ((n << 2 ^ n << 4) & 32)
        | ((n << 4 ^ n << 5) & 64)
        | ((n << 4 ^ n << 6) & 128)
}

/// The elements of GF(16) that `bytes` encode, two to a byte, in the extension field.
pub fn embed_all(bytes: &[u8]) -> Vec<u16> {
    let mut elements = vec![0; 2 * bytes.len()];
    for i in 0..bytes.len() {
        elements[2 * i] = embed(bytes[i]);
        elements[2 * i + 1] = embed(bytes[i] >> 4);
    }
    elements
}

/// The product in the AES field. Integer products of every third bit leave room for their carries.
/// Masks made from single bits would compile to selections, and those to loads under a secret mask.
#[inline(always)]
const fn mul256(a: u16, b: u16) -> u16 {
    let (a0, a1, a2, b0, b1, b2) = (a & 0x49, a & 0x92, a & 0x24, b & 0x49, b & 0x92, b & 0x24);
    let product = ((a0 * b0) ^ (a1 * b2) ^ (a2 * b1)) & 0x9249
        | ((a0 * b1) ^ (a1 * b0) ^ (a2 * b2)) & 0x2492
        | ((a0 * b2) ^ (a1 * b1) ^ (a2 * b0)) & 0x4924;
    fold(fold(product))
}

/// Replaces `x^8` by `x^4 + x^3 + x + 1`.
#[inline(always)]
const fn fold(product: u16) -> u16 {
    let high = product >> 8;
    (product & 255) ^ high ^ (high << 1) ^ (high << 3) ^ (high << 4)
}

#[inline(always)]
const fn mul65536(a: u16, b: u16) -> u16 {
    let (a0, a1, b0, b1) = (a & 255, a >> 8, b & 255, b >> 8);
    let (low, high) = (mul256(a0, b0), mul256(a1, b1));
    (low ^ mul256(high, 0x20)) | (mul256(a0 ^ a1, b0 ^ b1) ^ low) << 8
}

impl Field {
    /// The number of bits in an element.
    pub const fn bits(self) -> usize {
        match self {
            Self::Gf256 => 8,
            Self::Gf65536 => 16,
        }
    }

    /// The degree over GF(16).
    pub const fn nibbles(self) -> usize {
        self.bits() / 4
    }

    /// The product.
    #[inline]
    pub const fn mul(self, a: u16, b: u16) -> u16 {
        match self {
            Self::Gf256 => mul256(a, b),
            Self::Gf65536 => mul65536(a, b),
        }
    }

    /// Adds `a[i] * b[i]` to each `sum[i]`.
    pub fn add_products(self, sum: &mut [u16], a: &[u16], b: &[u16]) {
        assert!(sum.len() == a.len() && a.len() == b.len());
        match self {
            Self::Gf256 => {
                for i in 0..sum.len() {
                    sum[i] ^= mul256(a[i], b[i]);
                }
            }
            Self::Gf65536 => {
                for i in 0..sum.len() {
                    sum[i] ^= mul65536(a[i], b[i]);
                }
            }
        }
    }

    /// The inner product.
    pub fn dot(self, a: &[u16], b: &[u16]) -> u16 {
        assert!(a.len() == b.len());
        let mut sum = 0;
        match self {
            Self::Gf256 => {
                for i in 0..a.len() {
                    sum ^= mul256(a[i], b[i]);
                }
            }
            Self::Gf65536 => {
                for i in 0..a.len() {
                    sum ^= mul65536(a[i], b[i]);
                }
            }
        }
        sum
    }

    /// The elements that `bytes` encode.
    pub fn parse(self, bytes: &[u8]) -> Vec<u16> {
        let mut elements = vec![0; bytes.len() / (self.bits() / 8)];
        match self {
            Self::Gf256 => {
                for i in 0..elements.len() {
                    elements[i] = u16::from(bytes[i]);
                }
            }
            Self::Gf65536 => {
                for i in 0..elements.len() {
                    elements[i] = u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]);
                }
            }
        }
        elements
    }

    /// Inverse of [`parse`](Self::parse).
    pub fn serialize(self, elements: &[u16]) -> Vec<u8> {
        let width = self.bits() / 8;
        let mut bytes = Vec::with_capacity(width * elements.len());
        for i in 0..elements.len() {
            bytes.extend_from_slice(&elements[i].to_le_bytes()[..width]);
        }
        bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_embedding_respects_the_modulus_of_gf16() {
        let r = embed(2);
        assert_eq!([1, 2, 4, 8].map(embed), [1, 0xe0, mul256(r, r), mul256(r, mul256(r, r))]);
        assert_eq!(mul256(embed(8), r), r ^ 1);
        assert!((0..=255).all(|n| embed(n) == (0..4).fold(0, |sum, bit| sum ^ embed(n & 1 << bit))));
    }

    #[test]
    fn products_match_shift_and_add() {
        for (a, b) in (0..256).flat_map(|a| (0..256).map(move |b| (a, b))) {
            let times_x = |a: &u16| Some(a << 1 ^ if *a > 127 { 0x11b } else { 0 });
            let multiples = std::iter::successors(Some(a), times_x).take(8).enumerate();
            assert_eq!(
                mul256(a, b),
                multiples.filter(|(bit, _)| b >> bit & 1 == 1).fold(0, |sum, (_, a)| sum ^ a)
            );
        }
    }

    #[test]
    fn the_modulus_of_gf65536_is_irreducible() {
        // v^2 + v + x^5 has no root in GF(256).
        assert!((0..256).all(|v| mul256(v, v) ^ v != 0x20));
        assert_eq!(mul65536(0x100, 0x100), 0x120);
    }
}
