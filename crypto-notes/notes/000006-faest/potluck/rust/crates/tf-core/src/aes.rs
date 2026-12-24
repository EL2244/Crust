//! AES-128 encryption with AES-NI.

use crate::Gf128;
use std::arch::x86_64::*;

/// An expanded AES-128 key.
#[derive(Clone)]
pub struct Aes128 {
    round_keys: [Gf128; 11],
}

crate::spare!(Aes128 { round_keys });

/// The round constants of the key schedule.
pub const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// One full round: SubBytes, ShiftRows, MixColumns and AddRoundKey.
#[inline]
pub fn round(state: Gf128, round_key: Gf128) -> Gf128 {
    // SAFETY: the crate only compiles with AES-NI enabled.
    Gf128(unsafe { _mm_aesenc_si128(state.0, round_key.0) })
}

/// [`round`], except that calls run in the order written. The compiler otherwise tends to finish one
/// block before it starts the next, which leaves the pipeline half empty.
#[inline(always)]
pub fn ordered_round(state: Gf128, round_key: Gf128) -> Gf128 {
    if cfg!(taint) {
        return round(state, round_key);
    }
    let next;
    // SAFETY: the crate only compiles with AES-NI and AVX2 enabled, and only registers are used.
    unsafe {
        std::arch::asm!(
            "vaesenc {}, {}, {}",
            lateout(xmm_reg) next,
            in(xmm_reg) state.0,
            in(xmm_reg) round_key.0,
            options(nomem, nostack, preserves_flags),
        );
    }
    Gf128(next)
}

/// A round without MixColumns.
#[inline]
pub fn last_round(state: Gf128, round_key: Gf128) -> Gf128 {
    // SAFETY: the crate only compiles with AES-NI enabled.
    Gf128(unsafe { _mm_aesenclast_si128(state.0, round_key.0) })
}

#[inline]
fn next_round_key(Gf128(key): Gf128, rcon: u8) -> Gf128 {
    // SAFETY: the crate only compiles with AES-NI and AVX2 enabled.
    unsafe {
        // With four equal columns ShiftRows is the identity, leaving SubWord(RotWord(w3)).
        let rotated = _mm_shuffle_epi8(key, _mm_set1_epi32(0x0c0f_0e0d));
        let word = _mm_aesenclast_si128(rotated, _mm_set1_epi32(rcon.into()));
        let key = _mm_xor_si128(key, _mm_slli_si128::<4>(key));
        let key = _mm_xor_si128(key, _mm_slli_si128::<8>(key));
        Gf128(_mm_xor_si128(key, word))
    }
}

/// Stops the compiler from postponing the rounds until the caller stores the block, which would put
/// more round keys on the stack.
#[inline(always)]
fn computed_now(mut block: Gf128) -> Gf128 {
    if cfg!(taint) {
        return block;
    }
    // SAFETY: the block of assembly is empty.
    unsafe { std::arch::asm!("/* {} */", inout(xmm_reg) block.0, options(nomem, nostack, preserves_flags)) };
    block
}

/// Encrypts `N` blocks under a key that is used once. Values that the compiler puts on the stack are left
/// to [`guard`](crate::guard).
///
/// Expanding the key first is faster than expanding it between the rounds.
#[inline(always)]
pub fn encrypt_once<const N: usize>(key: Gf128, mut blocks: [Gf128; N]) -> [Gf128; N] {
    let cipher = Aes128::new(key);
    let round_keys = &cipher.round_keys;
    for block in &mut blocks {
        *block ^= round_keys[0];
        for &key in &round_keys[1..10] {
            *block = round(*block, key);
        }
        *block = computed_now(last_round(*block, round_keys[10]));
    }
    blocks
}

impl Aes128 {
    /// Expands `key`.
    #[inline]
    pub fn new(key: Gf128) -> Self {
        let mut round_keys = [key; 11];
        for (i, &rcon) in RCON.iter().enumerate() {
            round_keys[i + 1] = next_round_key(round_keys[i], rcon);
        }
        Self { round_keys }
    }

    /// The eleven round keys.
    pub fn round_keys(&self) -> &[Gf128; 11] {
        &self.round_keys
    }

    /// Encrypts `N` blocks, interleaved to fill the pipeline.
    #[inline]
    pub fn encrypt<const N: usize>(&self, mut blocks: [Gf128; N]) -> [Gf128; N] {
        for block in &mut blocks {
            *block ^= self.round_keys[0];
        }
        // SAFETY: the crate only compiles with AES-NI enabled.
        unsafe {
            for key in &self.round_keys[1..10] {
                for block in &mut blocks {
                    block.0 = _mm_aesenc_si128(block.0, key.0);
                }
            }
            for block in &mut blocks {
                block.0 = _mm_aesenclast_si128(block.0, self.round_keys[10].0);
            }
        }
        blocks
    }
}

impl Drop for Aes128 {
    #[inline]
    fn drop(&mut self) {
        crate::ct::wipe(&mut self.round_keys);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fips_197_vector() {
        let block = |hex: u128| Gf128::from_bytes(hex.to_be_bytes());
        let aes = Aes128::new(block(0x000102030405060708090a0b0c0d0e0f));
        let output = aes.encrypt([block(0x00112233445566778899aabbccddeeff)]);
        assert_eq!(output, [block(0x69c4e0d86a7b0430d8cdb78070b4c55a)]);
        assert_eq!(encrypt_once(aes.round_keys[0], [block(0x00112233445566778899aabbccddeeff)]), output);
    }
}
