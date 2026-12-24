//! The `Keccak-f[1600]` permutation, on one state or on eight at once.

/// The constants of step iota.
pub const ROUND_CONSTANTS: [u64; 24] = {
    let mut constants = [0; 24];
    let (mut lfsr, mut step) = (1u8, 0);
    while step < 24 * 7 {
        constants[step / 7] |= ((lfsr & 1) as u64) << ((1 << (step % 7)) - 1);
        lfsr = (lfsr << 1) ^ (0x71 * (lfsr >> 7));
        step += 1;
    }
    constants
};

/// The offsets of step rho, indexed by `x + 5 * y`.
pub const ROTATIONS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The permutation, on words indexed by `x + 5 * y`.
pub fn keccak_f(state: &mut [u64; 25]) {
    // With 32 vector registers the state never leaves them, which beats scalar code.
    #[cfg(target_feature = "avx512vl")]
    avx512::one(state);
    #[cfg(not(target_feature = "avx512vl"))]
    portable(state);
}

/// The permutation of eight states; `states[word][instance]`.
pub fn keccak_f_times8(states: &mut [[u64; 8]; 25]) {
    #[cfg(target_feature = "avx512vl")]
    avx512::eight(states);
    #[cfg(not(target_feature = "avx512vl"))]
    for instance in 0..8 {
        let mut state = std::array::from_fn(|word| states[word][instance]);
        portable(&mut state);
        states.iter_mut().zip(state).for_each(|(words, word)| words[instance] = word);
    }
}

/// Repeats `$body` with the constant `$i` from 0 to 4, so that indices and rotations are immediates.
macro_rules! unroll5 {
    ($i:ident, $body:expr) => { unroll5!($i, $body, 0 1 2 3 4) };
    ($i:ident, $body:expr, $($value:literal)*) => {{ $({ const $i: usize = $value; $body; })* }};
}

/// The 24 rounds on `$state`, given `a ^ b ^ c`, `a ^ (!b & c)`, a broadcast and a rotation.
macro_rules! rounds {
    ($state:ident, $xor3:expr, $chi:expr, $splat:expr, $rotate:ident) => {
        for constant in ROUND_CONSTANTS {
            let zero = $splat(0);
            let (mut parity, mut moved) = ([zero; 5], [zero; 25]);
            unroll5!(X, {
                let partial = $xor3($state[X], $state[X + 5], $state[X + 10]);
                parity[X] = $xor3(partial, $state[X + 15], $state[X + 20]);
            });
            unroll5!(X, {
                let (left, right) = (parity[(X + 4) % 5], $rotate::<1>(parity[(X + 1) % 5]));
                unroll5!(Y, {
                    let word = $xor3($state[X + 5 * Y], left, right);
                    moved[Y + 5 * ((2 * X + 3 * Y) % 5)] = $rotate::<{ ROTATIONS[X + 5 * Y] as i32 }>(word);
                });
            });
            unroll5!(Y, {
                let row = &moved[5 * Y..][..5];
                unroll5!(X, $state[X + 5 * Y] = $chi(row[X], row[(X + 1) % 5], row[(X + 2) % 5]));
            });
            $state[0] = $xor3($state[0], $splat(constant as i64), zero);
        }
    };
}

#[cfg(any(test, not(target_feature = "avx512vl")))]
fn portable(state: &mut [u64; 25]) {
    fn rotate<const BITS: i32>(word: u64) -> u64 {
        word.rotate_left(BITS as u32)
    }
    let (xor3, chi) = (|a: u64, b: u64, c: u64| a ^ b ^ c, |a: u64, b: u64, c: u64| a ^ (!b & c));
    // The address of `state` is loaded again after the rounds; the copy keeps the stores behind the fence.
    let mut words = *state;
    rounds!(words, xor3, chi, i64::cast_unsigned, rotate);
    crate::ct::settled(state, &[]).0.copy_from_slice(&words);
}

#[cfg(target_feature = "avx512vl")]
mod avx512 {
    use super::{ROTATIONS, ROUND_CONSTANTS};
    use std::arch::x86_64::*;

    pub fn one(words: &mut [u64; 25]) {
        let (xor3, chi) = (_mm_ternarylogic_epi64::<0x96>, _mm_ternarylogic_epi64::<0xd2>);
        // SAFETY: this module is only compiled with AVX-512VL enabled.
        unsafe {
            let mut state: [_; 25] = std::array::from_fn(|i| _mm_cvtsi64_si128(words[i] as i64));
            rounds!(state, xor3, chi, _mm_set1_epi64x, _mm_rol_epi64);
            *words = state.map(|word| _mm_cvtsi128_si64(word) as u64);
        }
    }

    pub fn eight(words: &mut [[u64; 8]; 25]) {
        let (xor3, chi) = (_mm512_ternarylogic_epi64::<0x96>, _mm512_ternarylogic_epi64::<0xd2>);
        let vectors = words.as_mut_ptr().cast::<[__m512i; 25]>();
        // SAFETY: AVX-512F is enabled, and `vectors` points to 1600 bytes of plain data.
        unsafe {
            let mut state = vectors.read_unaligned();
            rounds!(state, xor3, chi, _mm512_set1_epi64, _mm512_rol_epi64);
            vectors.write_unaligned(state);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_versions_agree() {
        let mut inputs = [[0; 8]; 25];
        crate::Prg::new([3; 32]).fill(crate::bits::bytes_mut(inputs.as_flattened_mut()));
        let mut outputs = inputs;
        keccak_f_times8(&mut outputs);
        for instance in 0..8 {
            let [mut single, mut reference] = [inputs.map(|words| words[instance]); 2];
            keccak_f(&mut single);
            portable(&mut reference);
            assert_eq!([single, outputs.map(|words| words[instance])], [reference; 2]);
        }
    }
}
