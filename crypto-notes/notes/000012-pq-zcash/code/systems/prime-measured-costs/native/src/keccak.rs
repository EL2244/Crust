//! TurboSHAKE128 on one block of 167 bytes, one call or eight at a time.

use std::arch::x86_64::*;

/// A 64-bit lane of the state, or the same lane of several states.
pub trait Lane: Copy {
    fn splat(x: u64) -> Self;
    fn xor(self, other: Self) -> Self;
    fn xor3(self, b: Self, c: Self) -> Self;
    /// self + (not b and c)
    fn chi(self, b: Self, c: Self) -> Self;
    fn rotate(self, by: u32) -> Self;
}

impl Lane for u64 {
    #[inline(always)]
    fn splat(x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn xor(self, other: u64) -> u64 {
        self ^ other
    }
    #[inline(always)]
    fn xor3(self, b: u64, c: u64) -> u64 {
        self ^ b ^ c
    }
    #[inline(always)]
    fn chi(self, b: u64, c: u64) -> u64 {
        self ^ (!b & c)
    }
    #[inline(always)]
    fn rotate(self, by: u32) -> u64 {
        self.rotate_left(by)
    }
}

impl Lane for __m512i {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        unsafe { _mm512_set1_epi64(x as i64) }
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        unsafe { _mm512_xor_si512(self, other) }
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        unsafe { _mm512_ternarylogic_epi64::<0x96>(self, b, c) }
    }
    #[inline(always)]
    fn chi(self, b: Self, c: Self) -> Self {
        unsafe { _mm512_ternarylogic_epi64::<0xd2>(self, b, c) }
    }
    #[inline(always)]
    fn rotate(self, by: u32) -> Self {
        unsafe { _mm512_rolv_epi64(self, _mm512_set1_epi64(by as i64)) }
    }
}

/// The constants of the last twelve rounds of Keccak-f[1600].
const ROUND: [u64; 12] = [
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// The rotation of lane x + 5y.
const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// Repeats a block for each of five constants, so that all indices are known when compiling.
macro_rules! five {
    ($i:ident => $body:block) => {{
        { const $i: usize = 0; $body }
        { const $i: usize = 1; $body }
        { const $i: usize = 2; $body }
        { const $i: usize = 3; $body }
        { const $i: usize = 4; $body }
    }};
}

/// Keccak-p[1600, 12].
#[inline(always)]
pub fn permute<L: Lane>(a: &mut [L; 25]) {
    for constant in ROUND {
        let mut parity = [a[0]; 5];
        five!(X => {
            parity[X] = a[X].xor3(a[X + 5], a[X + 10]).xor3(a[X + 15], a[X + 20]);
        });
        let mut turned = parity;
        five!(X => {
            turned[X] = parity[X].rotate(1);
        });
        let old = *a;
        five!(Y => {
            let mut row = parity;
            five!(X => {
                const FROM: usize = (X + 3 * Y) % 5;
                let lane = old[FROM + 5 * X].xor3(parity[(FROM + 4) % 5], turned[(FROM + 1) % 5]);
                row[X] = lane.rotate(RHO[FROM + 5 * X]);
            });
            five!(X => {
                a[X + 5 * Y] = row[X].chi(row[(X + 1) % 5], row[(X + 2) % 5]);
            });
        });
        a[0] = a[0].xor(L::splat(constant));
    }
}

/// 32 bytes of TurboSHAKE128, with the given domain byte, on a word, four words and a 7-byte number.
#[inline(always)]
pub fn block_hash<L: Lane>(key: &[u64; 4], body: &[L; 16], number: u64, domain: u8) -> [L; 4] {
    debug_assert!(number < 1 << 56 && domain < 0x80);
    let last = number | ((domain | 0x80) as u64) << 56;
    let mut state = std::array::from_fn(|i| match i {
        0..4 => L::splat(key[i]),
        4..20 => body[i - 4],
        20 => L::splat(last),
        _ => L::splat(0),
    });
    permute(&mut state);
    [state[0], state[1], state[2], state[3]]
}

/// Transposes eight rows of eight 64-bit lanes.
#[inline(always)]
pub fn transpose8(r: [__m512i; 8]) -> [__m512i; 8] {
    unsafe {
        let pairs: [__m512i; 8] = std::array::from_fn(|i| match i % 2 {
            0 => _mm512_unpacklo_epi64(r[i], r[i + 1]),
            _ => _mm512_unpackhi_epi64(r[i - 1], r[i]),
        });
        let even = |a, b| _mm512_shuffle_i64x2::<0x88>(a, b);
        let odd = |a, b| _mm512_shuffle_i64x2::<0xdd>(a, b);
        let mut out = r;
        for half in 0..2 {
            let [a, b, c, d] = [pairs[half], pairs[2 + half], pairs[4 + half], pairs[6 + half]];
            let (low_even, high_even) = (even(a, b), even(c, d));
            let (low_odd, high_odd) = (odd(a, b), odd(c, d));
            out[half] = even(low_even, high_even);
            out[2 + half] = even(low_odd, high_odd);
            out[4 + half] = odd(low_even, high_even);
            out[6 + half] = odd(low_odd, high_odd);
        }
        out
    }
}
