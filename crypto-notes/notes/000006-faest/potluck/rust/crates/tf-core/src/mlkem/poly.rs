//! The ring `Z_q[X] / (X^256 + 1)` of FIPS 203.
//!
//! Reduction is an exact multiply-and-shift, so there is no division and no conditional
//! subtraction that a compiler could turn into a branch.

use crate::shake::Xof;
use std::array::from_fn;
use std::hint::black_box;
use std::ops::{Add, Sub};

const Q: u32 = 3329;

/// `x / Q`, for `x < 2^31`. The largest argument in this file is below `128 Q^2`.
const fn quotient(x: u32) -> u32 {
    const RECIPROCAL: u64 = (1u64 << 43).div_ceil(Q as u64);
    const _: () = assert!(RECIPROCAL * Q as u64 - (1 << 43) <= 1 << (43 - 31));
    debug_assert!(x < 1 << 31);
    ((x as u64 * RECIPROCAL) >> 43) as u32
}

const fn reduce(x: u32) -> u32 {
    x - Q * quotient(x)
}

/// `17^(scale * BitRev7(i) + offset)` for each `i`.
const fn root_powers(scale: u32, offset: u32) -> [u32; 128] {
    let mut powers = [1; 128];
    let mut i = 0;
    while i < 128 {
        let mut exponent = scale * ((i as u8).reverse_bits() >> 1) as u32 + offset;
        while exponent > 0 {
            powers[i] = reduce(17 * powers[i]);
            exponent -= 1;
        }
        i += 1;
    }
    powers
}

const ZETAS: [u32; 128] = root_powers(1, 0);
const GAMMAS: [u32; 128] = root_powers(2, 1);

/// A polynomial or its NTT, with coefficients below `Q`.
#[derive(Clone, Copy)]
pub struct Poly([u32; 256]);

crate::spare!(Poly { 0 });

impl Default for Poly {
    fn default() -> Self {
        Self([0; 256])
    }
}

impl Poly {
    /// SampleNTT (Algorithm 7). The running time depends on the stream, which must be public.
    pub fn sample_by_rejection(stream: &mut Xof<168>) -> Self {
        let (mut out, mut filled) = (Self::default(), 0);
        while filled < 256 {
            for &[a, b, c] in stream.bytes::<168>().as_chunks().0 {
                let pair = u32::from_le_bytes([a, b, c, 0]);
                for candidate in [pair & 0xfff, pair >> 12] {
                    if candidate < Q && filled < 256 {
                        out.0[filled] = candidate;
                        filled += 1;
                    }
                }
            }
        }
        out
    }

    /// SamplePolyCBD (Algorithm 8) with eta = 2.
    pub fn sample_noise(bytes: &[u8; 128]) -> Self {
        Self(Self::decode(4, bytes).0.map(|x| reduce(Q + (x & 1) + (x >> 1 & 1) - (x >> 2 & 1) - (x >> 3))))
    }

    /// Algorithm 9.
    pub fn ntt(mut self) -> Self {
        // Coefficients grow by Q per layer.
        self.layer::<128>(forward_butterfly);
        self.layer::<64>(forward_butterfly);
        self.layer::<32>(forward_butterfly);
        self.layer::<16>(forward_butterfly);
        self.layer::<8>(forward_butterfly);
        self.layer::<4>(forward_butterfly);
        self.layer::<2>(forward_butterfly);
        Self(self.0.map(reduce))
    }

    /// Algorithm 10.
    pub fn inverse_ntt(mut self) -> Self {
        // Coefficients double per layer, up to 128 Q.
        self.layer::<2>(inverse_butterfly);
        self.layer::<4>(inverse_butterfly);
        self.layer::<8>(inverse_butterfly);
        self.layer::<16>(inverse_butterfly);
        self.layer::<32>(inverse_butterfly);
        self.layer::<64>(inverse_butterfly);
        self.layer::<128>(inverse_butterfly);
        Self(self.0.map(|x| reduce(3303 * x)))
    }

    /// Applies `butterfly(blocks, block, low, high)` to all coefficients `GAP` apart.
    #[inline]
    fn layer<const GAP: usize>(&mut self, butterfly: impl Fn(usize, usize, u32, u32) -> (u32, u32)) {
        for (block, [lows, highs]) in self.0.as_chunks_mut::<GAP>().0.as_chunks_mut().0.iter_mut().enumerate()
        {
            for (low, high) in lows.iter_mut().zip(highs) {
                (*low, *high) = butterfly(128 / GAP, block, *low, *high);
            }
        }
    }

    /// The inner product of two vectors of NTTs (Algorithms 11 and 12).
    pub fn dot(left: [&Self; 3], right: &[Self; 3]) -> Self {
        let mut out = Self::default();
        for (i, pair) in out.0.as_chunks_mut().0.iter_mut().enumerate() {
            let (mut low, mut middle, mut high) = (0, 0, 0);
            for (Self(a), Self(b)) in left.into_iter().zip(right) {
                low += a[2 * i] * b[2 * i];
                middle += a[2 * i] * b[2 * i + 1] + a[2 * i + 1] * b[2 * i];
                high += a[2 * i + 1] * b[2 * i + 1];
            }
            *pair = [reduce(low + reduce(high) * GAMMAS[i]), reduce(middle)];
        }
        out
    }

    /// ByteEncode (Algorithm 5) with `width` bits per coefficient.
    #[inline]
    pub fn encode(&self, width: usize, out: &mut [u8]) {
        assert_eq!(out.len(), 32 * width);
        for (eight, bytes) in self.0.chunks_exact(8).zip(out.chunks_exact_mut(width)) {
            let packed = eight.iter().rev().fold(0, |packed, &x| packed << width | u128::from(x));
            bytes.copy_from_slice(&packed.to_le_bytes()[..width]);
        }
    }

    /// ByteDecode (Algorithm 6), without reduction.
    #[inline]
    fn decode(width: usize, encoding: &[u8]) -> Self {
        assert_eq!(encoding.len(), 32 * width);
        let mut out = Self::default();
        for (eight, bytes) in out.0.as_chunks_mut::<8>().0.iter_mut().zip(encoding.chunks_exact(width)) {
            let packed = bytes.iter().rev().fold(0, |packed, &byte| packed << 8 | u128::from(byte));
            *eight = from_fn(|i| (packed >> (width * i)) as u32 & ((1 << width) - 1));
        }
        // An optimiser that knows a coefficient to be one bit may branch on it.
        black_box(out)
    }

    /// Reads a public polynomial at 12 bits per coefficient, refusing coefficients of `Q` or more.
    pub fn parse(encoding: &[u8]) -> Option<Self> {
        Some(Self::decode(12, encoding)).filter(|poly| poly.0.iter().all(|&x| x < Q))
    }

    /// Compress, then ByteEncode.
    #[inline]
    pub fn compress(&self, width: usize, out: &mut [u8]) {
        Self(self.0.map(|x| quotient((x << width) + Q / 2) & ((1 << width) - 1))).encode(width, out);
    }

    /// ByteDecode, then Decompress.
    #[inline]
    pub fn decompress(width: usize, encoding: &[u8]) -> Self {
        Self(Self::decode(width, encoding).0.map(|x| (x * Q + (1 << (width - 1))) >> width))
    }
}

fn forward_butterfly(blocks: usize, block: usize, low: u32, high: u32) -> (u32, u32) {
    let twisted = reduce(ZETAS[blocks + block] * high);
    (low + twisted, low + Q - twisted)
}

fn inverse_butterfly(blocks: usize, block: usize, low: u32, high: u32) -> (u32, u32) {
    (low + high, reduce(ZETAS[2 * blocks - 1 - block] * (high + 64 * Q - low)))
}

impl Add for Poly {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(from_fn(|i| reduce(self.0[i] + rhs.0[i])))
    }
}

impl Sub for Poly {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(from_fn(|i| reduce(self.0[i] + Q - rhs.0[i])))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transforms_do_not_overflow_on_extreme_inputs() {
        for bit in 0..9 {
            for parity in 0..2 {
                let poly = Poly(from_fn(|i| (Q - 1) * ((i as u32 >> bit ^ parity) & 1)));
                assert_eq!(poly.ntt().inverse_ntt().0, poly.0);
                assert_eq!(poly.inverse_ntt().ntt().0, poly.0);
            }
        }
    }

    #[test]
    fn parsing_refuses_the_modulus() {
        let parses = |x| {
            let mut encoding = [0; 384];
            Poly(from_fn(|i| if i == 255 { x } else { 0 })).encode(12, &mut encoding);
            Poly::parse(&encoding).is_some()
        };
        assert_eq!([Q - 1, Q, 4095].map(parses), [true, false, false]);
    }

    /// The vectors cannot show this for 4 and 10 bits, since decapsulation tolerates small errors.
    #[test]
    fn decompression_rounds_to_the_nearest_integer() {
        for (width, first) in [(1, 0), (4, 0), (10, 0), (10, 256), (10, 512), (10, 768)] {
            let (y, mut encoding) =
                (Poly(from_fn(|i| (first + i as u32) % (1 << width))), vec![0; 32 * width]);
            y.encode(width, &mut encoding);
            let exact = |y: u32| (f64::from(Q * y) / f64::from(1 << width)).round() as u32;
            assert_eq!(Poly::decompress(width, &encoding).0, y.0.map(exact));
        }
    }
}
