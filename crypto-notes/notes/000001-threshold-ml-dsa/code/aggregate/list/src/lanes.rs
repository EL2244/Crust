//! Registers of 512 bits, read as sixteen words of 32 bits, eight of 64 or sixty-four bytes.
#![allow(unsafe_code)]
pub use aggregate_simd::isa::*;

/// A register.
pub type V = __m512i;

macro_rules! views {
    ($($from:ident, $to:ident, $array:ty;)*) => {$(
        /// The register that holds these values, the first in the lowest bits.
        #[inline(always)]
        pub const fn $from(values: $array) -> V {
            // SAFETY: both types have 64 bytes, and each pattern of bits is a value of both.
            unsafe { core::mem::transmute(values) }
        }

        /// The values that the register holds.
        #[inline(always)]
        #[allow(dead_code)]
        pub const fn $to(register: V) -> $array {
            // SAFETY: as above.
            unsafe { core::mem::transmute(register) }
        }
    )*};
}
views! {
    from_i32, to_i32, [i32; 16];
    from_u64, to_u64, [u64; 8];
    from_u8, to_u8, [u8; 64];
}

/// The 64 bytes from this place on.
#[inline(always)]
pub fn window(bytes: &[u8], at: usize) -> V {
    from_u8(bytes[at..at + 64].try_into().expect("64 bytes"))
}

/// The same word in all sixteen places.
#[inline(always)]
pub fn all(word: i32) -> V {
    _mm512_set1_epi32(word)
}

/// Turns eight registers of eight words: word j of register i becomes word i of register j.
#[inline(always)]
pub fn turn(r: [V; 8]) -> [V; 8] {
    let pairs: [V; 8] = core::array::from_fn(|i| {
        let (a, b) = (r[i & !1], r[i | 1]);
        if i % 2 == 0 { _mm512_unpacklo_epi64(a, b) } else { _mm512_unpackhi_epi64(a, b) }
    });
    let step = |r: [V; 8], far: usize| -> [V; 8] {
        core::array::from_fn(|i| {
            let (a, b) = (r[i & !far], r[i | far]);
            if i & far == 0 { _mm512_shuffle_i64x2::<0x88>(a, b) } else { _mm512_shuffle_i64x2::<0xdd>(a, b) }
        })
    };
    step(step(pairs, 2), 4)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_turn_swaps_rows_and_columns() {
        let rows = core::array::from_fn(|i| from_u64(core::array::from_fn(|j| (8 * i + j) as u64)));
        for (j, column) in turn(rows).into_iter().enumerate() {
            assert_eq!(to_u64(column), core::array::from_fn(|i| (8 * i + j) as u64));
        }
    }
}
