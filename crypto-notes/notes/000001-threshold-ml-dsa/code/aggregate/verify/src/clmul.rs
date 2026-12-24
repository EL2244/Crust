//! Two 64-bit lanes with a carry-less product. The default build multiplies in software. With feature clmul
//! it takes PCLMULQDQ where the processor has it, and PMULL where the build's target names it.
#[cfg(feature = "clmul")]
use core::sync::atomic::AtomicU8;
#[cfg(feature = "clmul")]
use core::sync::atomic::Ordering::Relaxed;

/// 0 before detection, 1 for software, 2 for the instruction.
#[cfg(feature = "clmul")]
static MODE: AtomicU8 = AtomicU8::new(0);
/// Whether the carry-less instruction is in use.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
#[cfg(feature = "clmul")]
pub fn hw() -> bool {
    if !cfg!(any(
        all(target_arch = "x86_64", feature = "clmul"),
        all(target_arch = "aarch64", target_feature = "neon", feature = "clmul")
    )) {
        return false;
    }
    match MODE.load(Relaxed) {
        2 => true,
        1 => false,
        _ => detect(),
    }
}
#[cfg(feature = "clmul")]
#[cold]
fn detect() -> bool {
    let h = has_instruction();
    match MODE.compare_exchange(0, 1 + h as u8, Relaxed, Relaxed) {
        Ok(_) => h,
        Err(m) => m == 2,
    }
}
#[cfg(all(target_arch = "x86_64", feature = "clmul"))]
#[allow(unused_unsafe)]
fn has_instruction() -> bool {
    if cfg!(target_feature = "pclmulqdq") {
        return cfg!(target_feature = "pclmulqdq");
    }
    // SAFETY: CPUID exists on every x86_64 processor.
    pclmul_bit(unsafe { core::arch::x86_64::__cpuid(1).ecx })
}
#[cfg(all(target_arch = "x86_64", feature = "clmul"))]
fn pclmul_bit(ecx: u32) -> bool {
    ecx >> 1 & 1 == 1
}
/// PMULL is part of the AES extension, which the build's target must name.
#[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "clmul"))]
fn has_instruction() -> bool {
    cfg!(target_feature = "aes")
}
#[cfg(all(
    feature = "clmul",
    not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "neon")))
))]
fn has_instruction() -> bool {
    false
}

/// The bits of w at the places k modulo 4.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
const fn part(w: u64, k: u32) -> u128 {
    (w & (0x1111_1111_1111_1111 << (k % 4))) as u128
}
/// A quarter of the product a b, for r under 4. Parts with gaps of three bits multiply as integers, and the places r
/// modulo 4 are kept. The low four bits of a are taken apart, so that no column sums sixteen terms. Their product
/// with part r of b has one term in a column.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
const fn quarter(a: u64, b: u64, r: u32) -> u128 {
    let (low, high) = ((a & 15) as u128, a & !15);
    let even = part(high, 0).wrapping_mul(part(b, r)) ^ part(high, 2).wrapping_mul(part(b, r + 2));
    let odd = part(high, 1).wrapping_mul(part(b, r + 3)) ^ part(high, 3).wrapping_mul(part(b, r + 1));
    let places = 0x1111_1111_1111_1111_1111_1111_1111_1111 << r;
    ((even ^ odd) & places) ^ low.wrapping_mul(part(b, r))
}
/// The product of two polynomials over GF(2): low word, high word.
#[inline]
pub const fn soft(a: u64, b: u64) -> (u64, u64) {
    let p = quarter(a, b, 0) ^ quarter(a, b, 1) ^ quarter(a, b, 2) ^ quarter(a, b, 3);
    (p as u64, (p >> 64) as u64)
}

#[cfg(all(target_arch = "x86_64", feature = "clmul"))]
#[allow(unused_unsafe)]
mod imp {
    use core::arch::asm;
    use core::arch::x86_64::*;
    #[derive(Clone, Copy)]
    #[repr(transparent)]
    pub struct V(__m128i);
    impl V {
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn new(lo: u64, hi: u64) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_set_epi64x(hi as i64, lo as i64)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn get(self) -> [u64; 2] {
            // SAFETY: a 128-bit vector and two words have the same size, and every bit pattern is a word.
            unsafe { core::mem::transmute(self.0) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn xor(self, o: Self) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_xor_si128(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn los(self, o: Self) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_unpacklo_epi64(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn his(self, o: Self) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_unpackhi_epi64(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shl<const N: i32>(self) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_slli_epi64::<N>(self.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shr<const N: i32>(self) -> Self {
            // SAFETY: SSE2 is enabled at compile time, as lib.rs requires of this feature.
            unsafe { Self(_mm_srli_epi64::<N>(self.0)) }
        }
        /// Lane I & 1 of self times lane I >> 4 of o, by the instruction.
        ///
        /// # Safety
        /// hw() has returned true.
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub unsafe fn instr<const I: u8>(self, o: Self) -> Self {
            let mut r = self.0;
            // SAFETY: the instruction reads only its register operands and writes only r (pure, nomem,
            // nostack), and the processor has it because the caller has checked hw().
            #[cfg(target_feature = "avx")]
            unsafe {
                asm!("vpclmulqdq {r}, {a}, {b}, {i}", r = lateout(xmm_reg) r, a = in(xmm_reg) r, b = in(xmm_reg) o.0, i = const I, options(pure, nomem, nostack, preserves_flags))
            }
            // SAFETY: as above.
            #[cfg(not(target_feature = "avx"))]
            unsafe {
                asm!("pclmulqdq {r}, {b}, {i}", r = inout(xmm_reg) r, b = in(xmm_reg) o.0, i = const I, options(pure, nomem, nostack, preserves_flags))
            }
            Self(r)
        }
    }
}
#[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "clmul"))]
#[allow(unused_unsafe)]
mod imp {
    use core::arch::aarch64::*;
    use core::arch::asm;
    #[derive(Clone, Copy)]
    pub struct V(uint64x2_t);
    impl V {
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn new(lo: u64, hi: u64) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(vcombine_u64(vcreate_u64(lo), vcreate_u64(hi))) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn get(self) -> [u64; 2] {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { [vgetq_lane_u64::<0>(self.0), vgetq_lane_u64::<1>(self.0)] }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn xor(self, o: Self) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(veorq_u64(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn los(self, o: Self) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(vzip1q_u64(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn his(self, o: Self) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(vzip2q_u64(self.0, o.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shl<const N: i32>(self) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(vshlq_n_u64::<N>(self.0)) }
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shr<const N: i32>(self) -> Self {
            // SAFETY: NEON is enabled at compile time, as this module's cfg requires.
            unsafe { Self(vshrq_n_u64::<N>(self.0)) }
        }
        /// Lane I & 1 of self times lane I >> 4 of o, by the instruction.
        ///
        /// # Safety
        /// hw() has returned true.
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub unsafe fn instr<const I: u8>(self, o: Self) -> Self {
            let r;
            if I == 0x11 {
                // SAFETY: the instruction reads only its register operands and writes only r (pure, nomem,
                // nostack), and the processor has PMULL because the caller has checked hw().
                unsafe {
                    asm!(".arch_extension aes", "pmull2 {r:v}.1q, {a:v}.2d, {b:v}.2d", r = lateout(vreg) r, a = in(vreg) self.0, b = in(vreg) o.0, options(pure, nomem, nostack, preserves_flags))
                }
            } else {
                let (a, b) =
                    (if I & 1 == 1 { self.his(self) } else { self }, if I >> 4 == 1 { o.his(o) } else { o });
                // SAFETY: as for pmull2 above.
                unsafe {
                    asm!(".arch_extension aes", "pmull {r:v}.1q, {a:v}.1d, {b:v}.1d", r = lateout(vreg) r, a = in(vreg) a.0, b = in(vreg) b.0, options(pure, nomem, nostack, preserves_flags))
                }
            }
            Self(r)
        }
    }
}
#[cfg(not(any(
    all(target_arch = "x86_64", feature = "clmul"),
    all(target_arch = "aarch64", target_feature = "neon", feature = "clmul")
)))]
mod imp {
    #[derive(Clone, Copy)]
    pub struct V([u64; 2]);
    impl V {
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn new(lo: u64, hi: u64) -> V {
            V([lo, hi])
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn get(self) -> [u64; 2] {
            self.0
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn xor(self, o: V) -> V {
            V([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn los(self, o: V) -> V {
            V([self.0[0], o.0[0]])
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn his(self, o: V) -> V {
            V([self.0[1], o.0[1]])
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shl<const N: i32>(self) -> V {
            V([self.0[0] << N, self.0[1] << N])
        }
        #[cfg_attr(debug_assertions, inline)]
        #[cfg_attr(not(debug_assertions), inline(always))]
        pub fn shr<const N: i32>(self) -> V {
            V([self.0[0] >> N, self.0[1] >> N])
        }
    }
}
pub(crate) use imp::V;

impl V {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn zero() -> Self {
        Self::new(0, 0)
    }
    /// Lane I & 1 of self times lane I >> 4 of o, as a polynomial of 128 bits. A caller passes HW = true only
    /// after hw() has returned true.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn mul<const HW: bool, const I: u8>(self, o: Self) -> Self {
        #[cfg(all(
            feature = "clmul",
            any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "neon"))
        ))]
        if HW {
            debug_assert!(hw());
            // SAFETY: HW is true only if hw() returned true, as instr requires.
            return unsafe { self.instr::<I>(o) };
        }
        let (lo, hi) = soft(self.get()[(I & 1) as usize], o.get()[(I >> 4) as usize]);
        Self::new(lo, hi)
    }
    /// Reduces one polynomial of 128 bits into the low lane. HW is as for mul.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn reduce_one<const HW: bool>(self) -> Self {
        #[cfg(all(
            feature = "clmul",
            any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "neon"))
        ))]
        if HW {
            debug_assert!(hw());
            let c = Self::new(0x1b, 0);
            // SAFETY: HW is true here, so hw() returned true, as instr requires.
            return unsafe { self.xor(self.xor(self.instr::<1>(c)).instr::<1>(c)) };
        }
        self.reduce(self)
    }
    /// The product of a polynomial of degree below 127 with X.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn times_x(self) -> Self {
        self.shl::<1>().xor(Self::zero().los(self).shr::<63>())
    }
    /// Reduces two polynomials of 128 bits modulo X^64 + X^4 + X^3 + X + 1, one to a lane.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn reduce(self, o: Self) -> Self {
        let (lo, hi) = (self.los(o), self.his(o));
        let h = hi.xor(hi.shr::<63>()).xor(hi.shr::<61>().xor(hi.shr::<60>()));
        lo.xor(h).xor(h.shl::<1>()).xor(h.shl::<3>().xor(h.shl::<4>()))
    }
}

/// The default build never takes the instruction.
#[cfg(not(feature = "clmul"))]
#[inline(always)]
pub fn hw() -> bool {
    false
}
