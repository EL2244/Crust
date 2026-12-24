//! The routines of FrodoKEM (`crate::frodo`), and the choice among their variants.
//!
//! `aarch64` and `x86_64` carry the assembly and hold its only entries. Every entry has a name on
//! both architectures, so that the same Rust calls them. All but `sample` panic on the other one.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod aarch64;
#[cfg(fastfrodo_bench)]
mod bench;
#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) use aarch64::watch;
#[cfg(target_arch = "x86_64")]
mod x86_64;
#[cfg(all(test, target_arch = "x86_64"))]
pub(crate) use x86_64::watch;

#[cfg(target_arch = "aarch64")]
pub(crate) use aarch64::sample;
pub(crate) use aarch64::{as_tile, prepare, sa_tile, squeeze_rows, table_rows_as, table_rows_sa};
#[cfg(target_arch = "aarch64")]
pub(crate) use absent::{SteadyMultiply, aes_as, aes_sa, rows_as, rows_sa, shake_rows, sponge2};
#[cfg(target_arch = "x86_64")]
pub(crate) use x86_64::{
    SteadyMultiply, aes_as, aes_sa, rows_as, rows_sa, sample, shake_rows, sponge2,
};

/// The variant of the x86-64 products with the `A` of AES.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum AesForm {
    /// 512-bit VAES and VPDPWSSD.
    Vnni,
    /// As `Vnni`, with Winograd's inner product.
    Wino,
    /// 256-bit VAES and VPDPWSSD, on 32 registers.
    VnniYmm,
    /// 256-bit VAES.
    Vaes,
    /// AES-NI and AVX2.
    Aesni,
}

/// The variant of the x86-64 products with stored rows.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum RowsForm {
    /// AVX-512 with VPDPWSSD.
    Vnni,
    /// 256-bit VPDPWSSD, on 32 registers.
    VnniYmm,
    /// AVX2.
    Avx2,
}

/// The variant of the aarch64 products, and of the table that they read.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum Layout {
    /// 16-bit multiply-accumulate.
    Mla,
    /// 8-bit dot products.
    Dot,
}

/// The variant of the aarch64 routine that squeezes rows of `A`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum Squeeze {
    /// Two states, with the SHA-3 instructions.
    Two,
    /// Three states, with the SHA-3 instructions.
    Three,
    /// Four states.
    Four,
}

/// The variant of the x86-64 routine that writes rows of the `A` of SHAKE128.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum ShakeRows {
    /// Eight rows, in 512-bit registers.
    Zmm,
    /// Four rows, with AVX-512VL.
    Vl,
    /// Four rows, with AVX2.
    Avx2,
}

/// The x86-64 routine that steps two sponges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) struct Sponge2;

/// A variant that this processor runs. Only [`Form`]'s constructors make a value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Runs<T>(T);

#[cfg(verus_keep_ghost)]
verus! {

impl<T> View for Runs<T> {
    type V = T;

    closed spec fn view(&self) -> T {
        self.0
    }
}

} // verus!

impl<T: Copy> Runs<T> {
    /// The variant.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self@))]
    #[must_use]
    #[inline(always)]
    pub(crate) const fn get(self) -> T {
        self.0
    }

    /// The same value, from a constant that names the variant.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => requires variant == self@ ensures r == self))]
    #[must_use]
    #[inline(always)]
    pub(crate) const fn named(self, variant: T) -> Self {
        Self(variant)
    }
}

/// The routines that an operation calls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code, reason = "each architecture makes its own forms only")]
pub(crate) enum Form {
    /// The x86-64 routines.
    X86 {
        /// The products with the `A` of AES.
        aes: Runs<AesForm>,
        /// The products with stored rows.
        rows: Runs<RowsForm>,
        /// The routine for rows of `A`.
        shake: Runs<ShakeRows>,
        /// Whether to call `sponge2`.
        sponge2: Option<Runs<Sponge2>>,
        /// Whether the interleaved Keccak may squeeze noise in the products with the `A` of AES.
        ride: bool,
    },
    /// The aarch64 routines.
    Arm {
        /// The products.
        layout: Runs<Layout>,
        /// The routine for rows of `A`.
        squeeze: Runs<Squeeze>,
    },
}

impl Form {
    /// The x86-64 variants given, which the caller has checked that this processor runs.
    #[cfg(target_arch = "x86_64")]
    const fn x86(aes: AesForm, rows: RowsForm, shake: ShakeRows, sponge2: bool, ride: bool) -> Self {
        Self::X86 {
            aes: Runs(aes),
            rows: Runs(rows),
            shake: Runs(shake),
            sponge2: if sponge2 { Some(Runs(Sponge2)) } else { None },
            ride,
        }
    }

    /// The aarch64 variants given, which the caller has checked that this processor runs.
    #[cfg(target_arch = "aarch64")]
    const fn arm(layout: Layout, squeeze: Squeeze) -> Self {
        Self::Arm { layout: Runs(layout), squeeze: Runs(squeeze) }
    }

    /// The variants to use on this processor.
    #[must_use]
    #[inline(never)]
    pub(crate) fn detect() -> Self {
        #[cfg(target_arch = "x86_64")]
        let form = x86_64::detect();
        #[cfg(target_arch = "aarch64")]
        let form = aarch64::detect();
        #[cfg(fastfrodo_bench)]
        let form = bench::changed(form);
        form
    }

    /// Selections that cover every routine that this processor runs.
    #[cfg(test)]
    pub(crate) fn all() -> std::vec::Vec<Self> {
        #[cfg(target_arch = "x86_64")]
        return x86_64::all();
        #[cfg(target_arch = "aarch64")]
        aarch64::all()
    }
}

/// Stubs of the x86-64 entries, on aarch64.
#[cfg(target_arch = "aarch64")]
mod absent {
    use super::{AesForm, RowsForm, ShakeRows};

    /// Nothing on aarch64.
    pub(crate) struct SteadyMultiply(());

    impl SteadyMultiply {
        pub(crate) const fn begin() -> Self {
            Self(())
        }
    }

    macro_rules! absent {
        ($($name:ident($($ty:ty),*);)*) => {$(
            #[allow(clippy::too_many_arguments, reason = "the routine's own arguments")]
            pub(crate) fn $name($(_: $ty),*) {
                crate::error::refuse("kernels::frodo", "the routine is for x86-64")
            }
        )*};
    }

    absent! {
        aes_as(AesForm, &mut [u8], &[u8], &[u8; 176], &mut [u8], &mut [u8], usize, usize, usize);
        aes_sa(AesForm, &mut [u8], &[u8], &[u8; 176], &mut [u8], &mut [u8], usize, usize, usize);
        sponge2(&mut [u64; 50], &[u8], &mut [u8], usize, usize, usize);
        shake_rows(ShakeRows, &mut [u8], &[u8; 16], usize, usize, usize);
        rows_as(RowsForm, &mut [u8], &[u8], &[u8], usize, usize, usize);
        rows_sa(RowsForm, &mut [u8], &[u8], usize, &[u8], usize, usize);
    }
}
