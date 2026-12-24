//! The Keccak-f\[1600\] permutation on one state or on two, and the choice among routines.
//!
//! | Architecture | States | Routine | When |
//! |---|---|---|---|
//! | x86-64 | 1 | `sha3_keccak_f1600_x1_avx512` ([`x1_avx512`]) | AVX-512VL |
//! | x86-64 | 1 | `sha3_keccak_f1600_x1_scalar` ([`x86_64`]) | otherwise |
//! | x86-64 | 2 | `sha3_keccak_f1600_x2_avx2` ([`x86_64`]) | always |
//! | aarch64 | 1 | `sha3_keccak_f1600_x1_sha3` ([`aarch64`]) | SHA-3 instructions, except on Neoverse V1 to V3 |
//! | aarch64 | 1 | `sha3_keccak_f1600_x1_scalar` ([`aarch64`]) | otherwise |
//!
//! What a routine leaves in vector registers is cleared when the operation ends
//! (`crate::secret::Operation`).

use crate::cpu;
use crate::kernels::Table;

#[cfg(target_arch = "aarch64")]
mod aarch64;
#[cfg(target_arch = "x86_64")]
mod x1_avx512;
#[cfg(target_arch = "x86_64")]
mod x86_64;

/// Lanes in one state.
pub(crate) const LANES: usize = 25;

/// The 24 round constants of FIPS 202, which every routine takes.
pub(crate) static ROUND_CONSTANTS: Table<u64, 24> = Table([
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
]);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum X1 {
    Scalar,
    #[cfg(target_arch = "x86_64")]
    Avx512(cpu::x86_64::Avx512Vl),
    #[cfg(target_arch = "aarch64")]
    Sha3(cpu::aarch64::Sha3),
}

/// The routines for this processor. [`Keccak::detect`] is the only way to one outside tests, so the
/// check of the crate's floor has run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Keccak {
    x1: X1,
}

impl Keccak {
    #[must_use]
    #[inline]
    pub(crate) fn detect() -> Self {
        let _ = cpu::features();
        #[cfg(target_arch = "x86_64")]
        let x1 = cpu::x86_64::Avx512Vl::get().map_or(X1::Scalar, X1::Avx512);
        #[cfg(target_arch = "aarch64")]
        let x1 = match cpu::aarch64::Sha3::get() {
            Some(t) if aarch64::sha3_is_faster(cpu::features()) => X1::Sha3(t),
            _ => X1::Scalar,
        };
        Self { x1 }
    }

    /// Every choice of routines that this processor runs.
    #[cfg(test)]
    pub(crate) fn all_supported() -> Vec<Self> {
        #[cfg(target_arch = "x86_64")]
        let other = cpu::x86_64::Avx512Vl::get().map(X1::Avx512);
        #[cfg(target_arch = "aarch64")]
        let other = cpu::aarch64::Sha3::get().map(X1::Sha3);
        [X1::Scalar].into_iter().chain(other).map(|x1| Self { x1 }).collect()
    }

    /// Permutes one state.
    #[inline(always)]
    pub(crate) fn f1600(self, a: &mut [u64; LANES]) {
        match self.x1 {
            #[cfg(target_arch = "x86_64")]
            X1::Scalar => x86_64::keccak_f1600(a),
            #[cfg(target_arch = "aarch64")]
            X1::Scalar => aarch64::keccak_f1600(a),
            #[cfg(target_arch = "x86_64")]
            X1::Avx512(t) => x1_avx512::keccak_f1600(t, a),
            #[cfg(target_arch = "aarch64")]
            X1::Sha3(t) => aarch64::keccak_f1600_sha3(t, a),
        }
    }

    /// Permutes two consecutive states.
    #[inline(always)]
    pub(crate) fn f1600_pair(self, a: &mut [u64; 2 * LANES]) {
        #[cfg(target_arch = "x86_64")]
        x86_64::keccak_f1600_pair(a);
        #[cfg(target_arch = "aarch64")]
        a.as_chunks_mut::<LANES>().0.iter_mut().for_each(|state| self.f1600(state));
    }
}

#[cfg(kani)]
pub(crate) mod kani_proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha3::portable::keccak_f1600;

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn the_routine_follows_the_core() {
        use cpu::aarch64::{Features, bit};
        let faster = |bits| aarch64::sha3_is_faster(Features::from_words([bits]));
        assert!(faster(bit::SHA3) && !faster(bit::SHA3 | bit::NEOVERSE_V) && !faster(0));
        assert_eq!(Keccak::detect().x1 != X1::Scalar, aarch64::sha3_is_faster(cpu::features()));
    }

    /// Every choice agrees with the plain Rust, and with the Keccak team's value for the zero state.
    #[test]
    fn every_routine_agrees_with_the_plain_permutation() {
        let two: [u64; 2 * LANES] =
            core::array::from_fn(|i| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut want = two;
        want.as_chunks_mut::<LANES>().0.iter_mut().for_each(keccak_f1600);
        assert!(Keccak::all_supported().contains(&Keccak::detect()));
        for k in Keccak::all_supported() {
            let (mut pair, mut each) = (two, two);
            k.f1600_pair(&mut pair);
            each.as_chunks_mut::<LANES>().0.iter_mut().for_each(|state| k.f1600(state));
            assert_eq!((pair, each), (want, want), "{k:?}");
            let mut a = [0u64; LANES];
            k.f1600(&mut a);
            assert_eq!((a[0], a[24]), (0xF125_8F79_40E1_DDE7, 0xEAF1_FF7B_5CEC_A249), "{k:?}");
        }
    }
}
