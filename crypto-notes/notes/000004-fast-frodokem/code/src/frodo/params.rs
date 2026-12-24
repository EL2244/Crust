//! The twelve parameter sets (section 9.1 of the draft), with lengths in bytes.

#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::spec::kem as spec;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::word;
#[cfg(verus_keep_ghost)]
use super::spec::params;
use crate::sha3::RATE_128;
use crate::sha3::RATE_256;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Bytes of `seedA` and of `z`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SEED_A_LEN: usize = 16;
/// Bytes of the longest `s`, `u`, `k`, `pkh` and shared secret.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SEC_MAX: usize = 32;
/// Bytes of the longest `s || seedSE || z`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SEED_MAX: usize = 112;
/// Bytes of the longest `s || seedSE || z || pkh`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SEED_FORM_MAX: usize = 144;
/// Bytes of the longest `seedSE || k`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const DERIVED_MAX: usize = 96;
/// Bytes of an 8 by 8 matrix of 16-bit words.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SMALL_LEN: usize = 128;
/// Bytes of a sampling table: twelve words.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const TABLE_LEN: usize = 24;

/// The dimension `n`, which fixes the security level.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Level {
    /// FrodoKEM-640.
    N640,
    /// FrodoKEM-976.
    N976,
    /// FrodoKEM-1344.
    N1344,
}

/// What expands the matrix `A`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Prg {
    /// AES-128.
    Aes,
    /// SHAKE128.
    Shake,
}

/// A parameter set.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ParamSet {
    /// The level.
    pub(crate) level: Level,
    /// What expands `A`.
    pub(crate) prg: Prg,
    /// Whether this is eFrodoKEM.
    pub(crate) ephemeral: bool,
}

impl ParamSet {
    /// `n`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).n))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn n(self) -> usize {
        match self.level {
            Level::N640 => 640,
            Level::N976 => 976,
            Level::N1344 => 1344,
        }
    }

    /// `D`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).log_q))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn log_q(self) -> u32 {
        match self.level {
            Level::N640 => 15,
            Level::N976 => 16,
            Level::N1344 => 16,
        }
    }

    /// `B`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).b))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn b(self) -> usize {
        match self.level {
            Level::N640 => 2,
            Level::N976 => 3,
            Level::N1344 => 4,
        }
    }

    /// `lensec / 8`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).len_sec / 8))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn sec_len(self) -> usize {
        match self.level {
            Level::N640 => 16,
            Level::N976 => 24,
            Level::N1344 => 32,
        }
    }

    /// The rate of `SHAKE`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == rate(self)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn rate(self) -> usize {
        match self.level {
            Level::N640 => RATE_128,
            Level::N976 => RATE_256,
            Level::N1344 => RATE_256,
        }
    }

    /// Bytes of `b` and of `c1`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::packed_len(params(self))))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn packed_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        match self.level {
            Level::N640 => 9600,
            Level::N976 => 15_616,
            Level::N1344 => 21_504,
        }
    }

    /// Bytes of `c2`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::c2_len(params(self))))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn c2_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        match self.level {
            Level::N640 => 120,
            Level::N976 => 128,
            Level::N1344 => 128,
        }
    }

    /// Bytes of the whole blocks that hold the noise of key generation.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r as int % rate(self) as int == 0, 32 * params(self).n <= r < 32 * params(self).n + rate(self)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn keygen_noise_len(self) -> usize {
        match self.level {
            Level::N640 => 122 * 168,
            Level::N976 => 230 * 136,
            Level::N1344 => 317 * 136,
        }
    }

    /// Bytes of the whole blocks that hold the noise of encryption.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r as int % rate(self) as int == 0, 32 * params(self).n + 128 <= r, r == noise_len(self)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn noise_len(self) -> usize {
        match self.level {
            Level::N640 => 123 * 168,
            Level::N976 => 231 * 136,
            Level::N1344 => 318 * 136,
        }
    }

    /// Bytes of the whole blocks that hold the noise of one `n` by 8 matrix.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r as int % rate(self) as int == 0, 16 * params(self).n <= r < 16 * params(self).n + rate(self)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn first_noise_len(self) -> usize {
        match self.level {
            Level::N640 => 61 * 168,
            Level::N976 => 115 * 136,
            Level::N1344 => 159 * 136,
        }
    }

    /// The most blocks that the interleaved Keccak of an x86-64 product squeezes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == super::kernel::riding_blocks(params(self).n)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn riding_blocks(self) -> usize {
        match self.level {
            Level::N640 => 46,
            Level::N976 => 116,
            Level::N1344 => 159,
        }
    }

    /// `T_X(0)` to `T_X(d - 1)` as little-endian words, padded with 32767, which no value exceeds.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_table(self, r@)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn table(self) -> [u8; TABLE_LEN] {
        #[rustfmt::skip]
        let r = match self.level {
            Level::N640 => [0x23, 0x12, 0x33, 0x34, 0x63, 0x50, 0xf3, 0x64, 0x2b, 0x72, 0xa9, 0x79, 0x67, 0x7d, 0x0d, 0x7f, 0xb1, 0x7f, 0xe9, 0x7f, 0xfa, 0x7f, 0xfe, 0x7f],
            Level::N976 => [0x06, 0x16, 0x2b, 0x3e, 0x89, 0x5c, 0x9b, 0x6f, 0x8c, 0x79, 0xd9, 0x7d, 0x65, 0x7f, 0xdb, 0x7f, 0xf8, 0x7f, 0xfe, 0x7f, 0xff, 0x7f, 0xff, 0x7f],
            Level::N1344 => [0xb6, 0x23, 0xa6, 0x5b, 0x82, 0x76, 0x69, 0x7e, 0xd5, 0x7f, 0xfd, 0x7f, 0xff, 0x7f, 0xff, 0x7f, 0xff, 0x7f, 0xff, 0x7f, 0xff, 0x7f, 0xff, 0x7f],
        };
        proof! {
            assert forall|i: int| 0 <= i < 12 implies #[trigger] word(r@, i) == if i < params(self).d { params(self).t_x[i] } else { 32767 } && word(r@, i) <= 32767 by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8 || i == 9 || i == 10 || i == 11);
            }
        }
        r
    }

    /// Bytes of an `n` by 8 matrix of 16-bit words.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == 16 * params(self).n))]
    #[must_use]
    pub(crate) const fn wide_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        16 * self.n()
    }

    /// `lenSE / 8`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).len_se / 8))]
    #[must_use]
    pub(crate) const fn se_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        if self.ephemeral {
            self.sec_len()
        } else {
            2 * self.sec_len()
        }
    }

    /// `lensalt / 8`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == params(self).len_salt / 8))]
    #[must_use]
    pub(crate) const fn salt_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        if self.ephemeral {
            0
        } else {
            2 * self.sec_len()
        }
    }

    /// Bytes of `s || seedSE || z`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::seed_len(params(self))))]
    #[must_use]
    pub(crate) const fn seed_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        self.sec_len() + self.se_len() + SEED_A_LEN
    }

    /// Bytes of a public key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::pk_len(params(self))))]
    #[must_use]
    pub(crate) const fn pk_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        SEED_A_LEN + self.packed_len()
    }

    /// Bytes of a private key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::sk_len(params(self))))]
    #[must_use]
    pub(crate) const fn sk_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        2 * self.sec_len() + self.pk_len() + self.wide_len()
    }

    /// Bytes of a ciphertext.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec::ct_len(params(self))))]
    #[must_use]
    pub(crate) const fn ct_len(self) -> usize {
        proof! {
            lemma_params(self);
        }
        self.packed_len() + self.c2_len() + self.salt_len()
    }
}
