pub mod bits;
#[cfg(target_arch = "aarch64")]
mod bits_neon;
pub mod bits8;
pub mod block;
pub mod codec;
pub mod cx;
#[cfg_attr(target_arch = "aarch64", path = "encode_neon.rs")]
pub mod encode;
pub mod feed;
pub mod field;
pub mod fold;
pub mod hash;
pub mod high;
pub mod lane;
pub mod matrix;
#[cfg(target_arch = "aarch64")]
pub mod neon;
pub mod node;
pub mod parts;
pub mod par;
pub mod pcs;
pub mod product;
pub mod prove;
pub mod region;
pub mod registry;
pub mod rings;
pub mod shape;
pub mod shorter;
pub mod simd;
pub mod verify;
pub mod wide;
pub mod word;

/// Asks glibc's allocator to keep freed memory, so that a warm process does not fault its pages in again.
pub fn keep_memory() {
    #[cfg(target_env = "gnu")]
    {
        extern "C" {
            fn mallopt(param: i32, value: i32) -> i32;
        }
        // M_MMAP_MAX, M_TRIM_THRESHOLD, M_TOP_PAD
        unsafe { (mallopt(-4, 0), mallopt(-1, i32::MAX), mallopt(-2, 64 << 20)) };
    }
}
