//! The AES field: bitsliced for secrets, and byte by byte for deriving public tables.

use std::array::from_fn;
use tf_core::sliced::Wide;

/// 512 elements of the AES field.
pub type Byte = [Wide; 8];

#[inline(always)]
pub fn add<const N: usize>(a: [Wide; N], b: [Wide; N]) -> [Wide; N] {
    from_fn(|bit| a[bit] ^ b[bit])
}

#[inline(always)]
pub fn mul(a: Byte, b: Byte) -> Byte {
    let mut p = [Wide::ZERO; 8];
    for power in (0..8).rev() {
        let doubled = [p[7], p[0] ^ p[7], p[1], p[2] ^ p[7], p[3] ^ p[7], p[4], p[5], p[6]];
        for bit in 0..8 {
            p[bit] = doubled[bit] ^ (a[bit] & b[power]);
        }
    }
    p
}

/// The low `O` bits of a linear map. Inlining turns `images` into straight-line XORs.
#[inline(always)]
pub fn apply<const I: usize, const O: usize>(images: [u8; I], input: [Wide; I]) -> [Wide; O] {
    let mut out = [Wide::ZERO; O];
    for o in 0..O {
        for i in 0..I {
            if images[i] >> o & 1 == 1 {
                out[o] = out[o] ^ input[i];
            }
        }
    }
    out
}

/// The F2-linear map on `$n` bits that sends bit number `$i` to `$image`.
macro_rules! linear {
    ($n:literal, |$i:ident| $image:expr) => {{
        let (mut images, mut $i) = ([0u8; $n], 0);
        while $i < $n {
            images[$i] = $image;
            $i += 1;
        }
        images
    }};
}
pub(super) use linear;

pub const fn times(a: u8, b: u8) -> u8 {
    if b == 0 { 0 } else { (a * (b & 1)) ^ times((a << 1) ^ (0x1b * (a >> 7)), b >> 1) }
}

pub const fn power(base: u8, exponent: usize) -> u8 {
    if exponent == 0 {
        1
    } else {
        times(if exponent % 2 == 1 { base } else { 1 }, power(times(base, base), exponent / 2))
    }
}

pub const fn image(map: &[u8], input: u8) -> u8 {
    if let [first, rest @ ..] = map { (*first * (input & 1)) ^ image(rest, input >> 1) } else { 0 }
}

pub const fn preimage(map: &[u8], output: u8) -> u8 {
    let mut input = 0;
    while image(map, input) != output {
        input += 1;
    }
    input
}

/// A root of `x^4 + x + 1`. Its fifth power is a root of `x^2 + x + 1`.
pub const G: u8 = 0x5c;
const _: () = assert!(power(G, 4) == G ^ 1);

/// From and to the coordinates `(a, b)` of `a + b x`, with `a` and `b` in GF(16).
pub const FROM_GF16: [u8; 8] = linear!(8, |i| times(1 << (i / 4), power(G, i % 4)));
pub const TO_GF16: [u8; 8] = linear!(8, |i| preimage(&FROM_GF16, 1 << i));
