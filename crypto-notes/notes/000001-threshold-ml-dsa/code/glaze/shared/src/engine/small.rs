//! The field K = GF(2)[z] / (z^8 + z^4 + z^3 + z + 1): public elements as bytes, and wires, which hold one secret
//! element for each attempt in eight planes of bits.
use zeroize::Zeroize;

/// z a, for a public a.
pub fn double(a: u8) -> u8 {
    (a << 1) ^ (0x1b & (a >> 7).wrapping_neg())
}

/// a b, for public a and b.
pub fn mul(a: u8, b: u8) -> u8 {
    let (mut out, mut a) = (0, a);
    for c in 0..8 {
        if (b >> c) & 1 == 1 {
            out ^= a;
        }
        a = double(a);
    }
    out
}

/// 1 / a for a public a, as a^254.
pub fn inverse(a: u8) -> u8 {
    let (mut out, mut square) = (1, a);
    for _ in 1..8 {
        square = mul(square, square);
        out = mul(out, square);
    }
    out
}

/// The weight of the node i among the nodes 0 to n - 1, at the element x.
pub fn weight(i: usize, n: usize, x: u8) -> u8 {
    let mut out = 1;
    for m in 0..n {
        if m != i {
            out = mul(out, mul(x ^ m as u8, inverse((i ^ m) as u8)));
        }
    }
    out
}

/// The weight L_j of the place j in interpolation at 0 from all t places. Place p is the element p + 1.
pub fn lagrange(t: usize, j: usize) -> u8 {
    let mut out = 1;
    for l in 0..t {
        if l != j {
            out = mul(out, mul(l as u8 + 1, inverse((l as u8 + 1) ^ (j as u8 + 1))));
        }
    }
    out
}

/// One element of K for each attempt: bit c of attempt k is bit k mod 64 of word c W + k / 64. Bits past the last
/// attempt mean nothing.
pub struct Wire(pub Vec<u64>);

impl Drop for Wire {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Wire {
    /// Zero, on this many words to a plane.
    pub fn zero(words: usize) -> Wire {
        Wire(vec![0; 8 * words])
    }

    /// One.
    pub fn one(words: usize) -> Wire {
        let mut out = Wire::zero(words);
        out.0[..words].fill(u64::MAX);
        out
    }

    /// Words of a plane.
    pub fn words(&self) -> usize {
        self.0.len() / 8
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

    /// Adds public bits, one for each attempt.
    pub fn add_bits(&mut self, bits: &[u64]) {
        for i in 0..bits.len() {
            self.0[i] ^= bits[i];
        }
    }

    /// Adds x in the attempts whose public bit is zero.
    pub fn add_unless(&mut self, x: &Wire, bits: &[u64]) {
        let w = self.words();
        for c in 0..8 {
            for i in 0..w {
                self.0[c * w + i] ^= x.0[c * w + i] & !bits[i];
            }
        }
    }

    /// Adds the product of two wires.
    pub fn add_product(&mut self, x: &Wire, y: &Wire) {
        let w = self.words();
        for i in 0..w {
            let mut p = [0u64; 15];
            for a in 0..8 {
                for b in 0..8 {
                    p[a + b] ^= x.0[a * w + i] & y.0[b * w + i];
                }
            }
            for k in (8..15).rev() {
                p[k - 8] ^= p[k];
                p[k - 7] ^= p[k];
                p[k - 5] ^= p[k];
                p[k - 4] ^= p[k];
            }
            for c in 0..8 {
                self.0[c * w + i] ^= p[c];
            }
        }
    }

    /// The coefficient of 1 in the product with a public element, for each attempt.
    pub fn bit_times(&self, l: u8) -> Vec<u64> {
        let w = self.words();
        let (mut out, mut column) = (vec![0u64; w], l);
        for c in 0..8 {
            if column & 1 == 1 {
                for i in 0..w {
                    out[i] ^= self.0[c * w + i];
                }
            }
            column = double(column);
        }
        out
    }
}

/// Writes the first count bits of some words into a string of bits, which holds zeros from bit at on.
pub fn put_bits(out: &mut [u64], at: usize, words: &[u64], count: usize) {
    let (first, shift) = (at / 64, at % 64);
    for i in 0..count.div_ceil(64) {
        let left = count - 64 * i;
        let x = if left < 64 { words[i] & ((1 << left) - 1) } else { words[i] };
        out[first + i] |= x << shift;
        if shift != 0 && first + i + 1 < out.len() {
            out[first + i + 1] |= x >> (64 - shift);
        }
    }
}

/// The count bits of a string of bytes from bit at on, in words with zeros past the last.
pub fn take_bits(bytes: &[u8], at: usize, count: usize) -> Vec<u64> {
    let mut out = vec![0u64; count.div_ceil(64)];
    for k in 0..count {
        out[k / 64] |= (((bytes[(at + k) / 8] >> ((at + k) % 8)) & 1) as u64) << (k % 64);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wires_multiply_as_bytes_do() {
        assert_eq!((mul(0x57, 0x83), mul(0x53, inverse(0x53))), (0xc1, 1));
        let plane = |of: &dyn Fn(usize) -> u8| {
            let mut w = Wire::zero(1024);
            for k in 0..65536 {
                for c in 0..8 {
                    w.0[c * 1024 + k / 64] |= ((of(k) >> c) as u64 & 1) << (k % 64);
                }
            }
            w
        };
        let mut got = Wire::zero(1024);
        got.add_product(&plane(&|k| k as u8), &plane(&|k| (k >> 8) as u8));
        assert_eq!(got.0, plane(&|k| mul(k as u8, (k >> 8) as u8)).0);
        assert_eq!(plane(&|k| k as u8).bit_times(0x9d), plane(&|k| mul(k as u8, 0x9d)).0[..1024]);
    }

    #[test]
    fn bits_come_back() {
        let (mut out, words) = (vec![0; 19], [0x0123_4567_89ab_cdefu64, u64::MAX, 0x55]);
        for i in 0..9 {
            put_bits(&mut out, 131 * i, &words, 131);
        }
        let bytes: Vec<u8> = out.iter().flat_map(|w| w.to_le_bytes()).collect();
        for i in 0..9 {
            assert_eq!(take_bits(&bytes, 131 * i, 131), [words[0], words[1], 5]);
        }
    }
}
