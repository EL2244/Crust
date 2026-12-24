//! Symmetric primitives, ML-KEM, binary fields and bit matrices.
//!
//! Bit strings are little-endian throughout, which is how we read the FAEST specification: bit `i` is
//! bit `i % 8` of byte `i / 8`. Unless a function says otherwise, its running time and memory accesses
//! depend only on the lengths, indices and offsets that it is given.

#[cfg(not(all(target_feature = "aes", target_feature = "pclmulqdq", target_feature = "avx2")))]
compile_error!("an x86-64 CPU with AES-NI, PCLMULQDQ and AVX2 is required");

pub mod aes;
#[cfg(all(target_os = "linux", target_env = "gnu"))]
pub mod alloc;
pub mod bits;
pub mod ct;
pub mod gf128;
pub mod guard;
mod keccak;
pub mod mlkem;
pub mod prg;
pub mod shake;
pub mod sliced;
pub mod tally;

pub use bits::BitMatrix;
pub use gf128::Gf128;
pub use prg::Prg;

/// Repeats a block once for each listed value, for hot loops that the compiler declines to unroll.
#[macro_export]
macro_rules! unroll {
    ($index:ident in [$($value:expr),*] $body:block) => {
        $({
            let $index: usize = $value;
            $body
        })*
    };
}
