//! A vector of 512 bits, as eight 64-bit or sixteen 32-bit lanes. It is one register with AVX-512, two with AVX2 and four with NEON.
//! Most kernels of the prover are written once, on this type and on X.
#[cfg_attr(target_arch = "aarch64", path = "simd_neon.rs")]
#[cfg_attr(target_arch = "x86_64", path = "simd_x86.rs")]
mod arch;
pub use arch::*;

impl V {
    #[inline(always)]
    pub const fn from_bytes(w: [u8; 64]) -> V {
        unsafe { std::mem::transmute(w) }
    }
    #[inline(always)]
    pub fn bytes(self) -> [u8; 64] {
        unsafe { std::mem::transmute(self) }
    }
    #[inline(always)]
    pub fn quarters(self) -> [X; 4] {
        unsafe { std::mem::transmute(self) }
    }
    /// Transposes the 8 by 8 bytes.
    #[inline(always)]
    pub fn transpose8(self) -> V {
        const IX: V = V::from_bytes({
            let (mut a, mut i) = ([0; 64], 0);
            while i < 64 {
                a[i] = (i % 8 * 8 + i / 8) as u8;
                i += 1;
            }
            a
        });
        self.permute8(IX)
    }
    #[inline(always)]
    pub fn from_words(w: [u64; 8]) -> V {
        unsafe { std::mem::transmute(w) }
    }
    #[inline(always)]
    pub fn words(self) -> [u64; 8] {
        unsafe { std::mem::transmute(self) }
    }
    #[inline(always)]
    pub fn from_halves(w: [u32; 16]) -> V {
        unsafe { std::mem::transmute(w) }
    }
    #[inline(always)]
    pub fn halves(self) -> [u32; 16] {
        unsafe { std::mem::transmute(self) }
    }
}

/// Transposes 64 by 64 bits in each of the eight lanes: bit j of out[i] is bit i of in[j].
#[inline]
pub fn transpose64(a: &mut [V; 64]) {
    macro_rules! stage {
        ($s:expr, $m:expr) => {
            let m = V::splat64($m);
            for k in (0..64).step_by(2 * $s) {
                for i in k..k + $s {
                    let (x, y) = (a[i], a[i + $s]);
                    a[i] = m.select(x, y.shl64::<$s>());
                    a[i + $s] = m.select(x.shr64::<$s>(), y);
                }
            }
        };
    }
    stage!(32, 0x00000000ffffffff);
    stage!(16, 0x0000ffff0000ffff);
    stage!(8, 0x00ff00ff00ff00ff);
    stage!(4, 0x0f0f0f0f0f0f0f0f);
    stage!(2, 0x3333333333333333);
    stage!(1, 0x5555555555555555);
}
