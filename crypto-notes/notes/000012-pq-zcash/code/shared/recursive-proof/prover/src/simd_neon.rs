//! The types V and X on AArch64: X is one NEON register and V is four.
use super::V as Wide;
use std::arch::aarch64::*;

#[cfg(not(any(target_feature = "aes", feature = "no-clmul")))]
compile_error!("build with RUSTFLAGS=\"-C target-feature=+aes\", which gives PMULL");

pub const AVX512: bool = false;
pub const GFNI: bool = false;

/// A vector of 128 bits: two words, or four 32-bit lanes.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct X(pub uint64x2_t);
#[derive(Clone, Copy)]
#[repr(C)]
pub struct V(pub [X; 4]);

impl X {
    #[inline(always)]
    fn u32(self) -> uint32x4_t {
        unsafe { vreinterpretq_u32_u64(self.0) }
    }
    #[inline(always)]
    fn u8(self) -> uint8x16_t {
        unsafe { vreinterpretq_u8_u64(self.0) }
    }
    #[inline(always)]
    fn of32(x: uint32x4_t) -> X {
        unsafe { X(vreinterpretq_u64_u32(x)) }
    }
    #[inline(always)]
    fn of8(x: uint8x16_t) -> X {
        unsafe { X(vreinterpretq_u64_u8(x)) }
    }
    #[inline(always)]
    pub fn zero() -> X {
        X::splat(0)
    }
    #[inline(always)]
    pub fn new(lo: u64, hi: u64) -> X {
        unsafe { X(vcombine_u64(vcreate_u64(lo), vcreate_u64(hi))) }
    }
    #[inline(always)]
    pub fn word(x: u64) -> X {
        X::new(x, 0)
    }
    #[inline(always)]
    pub fn splat(x: u64) -> X {
        unsafe { X(vdupq_n_u64(x)) }
    }
    #[inline(always)]
    pub fn splat32(x: u32) -> X {
        unsafe { X::of32(vdupq_n_u32(x)) }
    }
    #[inline(always)]
    pub fn load(w: &[u64]) -> X {
        assert!(w.len() >= 2);
        unsafe { X(vld1q_u64(w.as_ptr())) }
    }
    #[inline(always)]
    pub fn words(self) -> [u64; 2] {
        unsafe { std::mem::transmute(self) }
    }
    #[inline(always)]
    pub fn lo(self) -> u64 {
        unsafe { vgetq_lane_u64::<0>(self.0) }
    }
    #[inline(always)]
    pub fn xor(self, o: X) -> X {
        unsafe { X(veorq_u64(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn and(self, o: X) -> X {
        unsafe { X(vandq_u64(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn xor3(self, b: X, c: X) -> X {
        self.xor(b.xor(c))
    }
    #[inline(always)]
    pub fn select(self, a: X, b: X) -> X {
        unsafe { X(vbslq_u64(self.0, a.0, b.0)) }
    }
    #[inline(always)]
    pub fn shl64<const N: i32>(self) -> X {
        unsafe { X(vshlq_n_u64::<N>(self.0)) }
    }
    #[inline(always)]
    pub fn shr64<const N: i32>(self) -> X {
        unsafe { X(vshrq_n_u64::<N>(self.0)) }
    }
    /// A shift by n places to the left, or by -n to the right. A constant n gives the immediate form.
    #[inline(always)]
    fn shift64(self, n: i64) -> X {
        unsafe { X(vshlq_u64(self.0, vdupq_n_s64(n))) }
    }
    /// Carry-less product; bit 0 of M picks the word of self, bit 4 that of o.
    #[cfg(not(feature = "no-clmul"))]
    #[inline(always)]
    pub fn clmul<const M: i32>(self, o: X) -> X {
        unsafe {
            let (a, b) = (vreinterpretq_p64_u64(self.0), vreinterpretq_p64_u64(o.0));
            let p = match M {
                0 => vmull_p64(vgetq_lane_p64::<0>(a), vgetq_lane_p64::<0>(b)),
                0x11 => vmull_high_p64(a, b),
                1 => vmull_high_p64(a, vdupq_laneq_p64::<0>(b)),
                _ => vmull_high_p64(vdupq_laneq_p64::<0>(a), b),
            };
            X(vreinterpretq_u64_p128(p))
        }
    }
    /// The same from products of bytes (Camara, Gouvea, Lopez and Dahab), for cores without the 64-bit instruction.
    #[cfg(feature = "no-clmul")]
    #[inline(always)]
    pub fn clmul<const M: i32>(self, o: X) -> X {
        unsafe {
            let half = |x: X, high: bool| vreinterpret_p8_u8(if high { vget_high_u8(x.u8()) } else { vget_low_u8(x.u8()) });
            let (a, b) = (half(self, M & 1 == 1), half(o, M & 16 == 16));
            let mul = |x, y| vreinterpretq_u64_p16(vmull_p8(x, y));
            // t holds the products of bytes whose places differ by i modulo 8; those that wrapped move to the other word
            let unwrap = |t: uint64x2_t, keep: u64| {
                let (lo, hi) = (vget_low_u64(t), vget_high_u64(t));
                let h = vand_u64(hi, vcreate_u64(keep));
                vreinterpretq_u8_u64(vcombine_u64(veor_u64(veor_u64(lo, hi), h), h))
            };
            let t1 = unwrap(veorq_u64(mul(vext_p8::<1>(a, a), b), mul(a, vext_p8::<1>(b, b))), 0x0000ffffffffffff);
            let t2 = unwrap(veorq_u64(mul(vext_p8::<2>(a, a), b), mul(a, vext_p8::<2>(b, b))), 0x00000000ffffffff);
            let t3 = unwrap(veorq_u64(mul(vext_p8::<3>(a, a), b), mul(a, vext_p8::<3>(b, b))), 0x000000000000ffff);
            let t4 = unwrap(mul(a, vext_p8::<4>(b, b)), 0);
            let s = veorq_u8(
                veorq_u8(vextq_u8::<15>(t1, t1), vextq_u8::<14>(t2, t2)),
                veorq_u8(vextq_u8::<13>(t3, t3), vextq_u8::<12>(t4, t4)),
            );
            X::of8(s).xor(X(mul(a, b)))
        }
    }
    #[inline(always)]
    pub fn unpacklo64(self, o: X) -> X {
        unsafe { X(vzip1q_u64(self.0, o.0)) }
    }
    #[inline(always)]
    pub fn unpackhi64(self, o: X) -> X {
        unsafe { X(vzip2q_u64(self.0, o.0)) }
    }
    /// The low halves of the words of a and b, and the high halves.
    #[inline(always)]
    pub fn split32(a: X, b: X) -> (X, X) {
        unsafe { (X::of32(vuzp1q_u32(a.u32(), b.u32())), X::of32(vuzp2q_u32(a.u32(), b.u32()))) }
    }
    #[inline(always)]
    pub fn from_halves(w: [u32; 4]) -> X {
        unsafe { std::mem::transmute(w) }
    }
    #[inline(always)]
    pub fn add32(self, o: X) -> X {
        unsafe { X::of32(vaddq_u32(self.u32(), o.u32())) }
    }
    #[inline(always)]
    pub fn add64(self, o: X) -> X {
        unsafe { X(vaddq_u64(self.0, o.0)) }
    }
    #[inline(always)]
    fn bytes_by(self, ix: [u8; 16]) -> X {
        unsafe { X::of8(vqtbl1q_u8(self.u8(), std::mem::transmute(ix))) }
    }
    #[inline(always)]
    pub fn ror32<const N: i32>(self) -> X {
        unsafe {
            let a = self.u32();
            match N {
                16 => X(vreinterpretq_u64_u16(vrev32q_u16(vreinterpretq_u16_u32(a)))),
                8 => self.bytes_by([1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12]),
                _ => X::of32(vsriq_n_u32::<N>(vshlq_u32(a, vdupq_n_s32(32 - N)), a)),
            }
        }
    }
    #[inline(always)]
    pub fn ror64<const N: i32>(self) -> X {
        unsafe {
            match N {
                32 => X::of32(vrev64q_u32(self.u32())),
                24 => self.bytes_by([3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10]),
                16 => self.bytes_by([2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9]),
                63 => X(vsraq_n_u64::<63>(vaddq_u64(self.0, self.0), self.0)),
                _ => X(vsriq_n_u64::<N>(self.shift64(64 - N as i64).0, self.0)),
            }
        }
    }
    /// Lane i of the result is lane (M >> 2 i) & 3.
    #[inline(always)]
    pub fn shuffle32<const M: i32>(self) -> X {
        unsafe {
            let a = self.u32();
            match M {
                0x39 => X::of32(vextq_u32::<1>(a, a)),
                0x4e => X::of32(vextq_u32::<2>(a, a)),
                0x93 => X::of32(vextq_u32::<3>(a, a)),
                _ => self.bytes_by(std::array::from_fn(|i| ((M as usize >> (i / 4 * 2) & 3) * 4 + i % 4) as u8)),
            }
        }
    }
}

macro_rules! each {
    ($($name:ident($($o:ident),*);)*) => { $(
        #[inline(always)]
        pub fn $name(self, $($o: V),*) -> V {
            V([self.0[0].$name($($o.0[0]),*), self.0[1].$name($($o.0[1]),*), self.0[2].$name($($o.0[2]),*), self.0[3].$name($($o.0[3]),*)])
        }
    )* };
}
impl V {
    #[inline(always)]
    pub fn by_quarter(f: impl Fn(usize) -> X) -> V {
        V([f(0), f(1), f(2), f(3)])
    }
    each! { xor(o); and(o); xor3(b, c); select(a, b); add32(o); add64(o); unpacklo64(o); unpackhi64(o); }
    #[inline(always)]
    pub fn zero() -> V {
        V([X::zero(); 4])
    }
    #[inline(always)]
    pub fn splat64(x: u64) -> V {
        V([X::splat(x); 4])
    }
    #[inline(always)]
    pub fn splat32(x: u32) -> V {
        V([X::splat32(x); 4])
    }
    #[inline(always)]
    pub fn splat128(x: X) -> V {
        V([x; 4])
    }
    /// # Safety
    /// Eight words must be readable at p.
    #[inline(always)]
    pub unsafe fn load(p: *const u64) -> V {
        (p as *const V).read_unaligned()
    }
    /// # Safety
    /// min(n, 8) words must be readable at p.
    #[inline(always)]
    pub unsafe fn load_n(p: *const u64, n: usize) -> V {
        if n >= 8 {
            return V::load(p);
        }
        let mut t = [0u64; 8];
        std::ptr::copy_nonoverlapping(p, t.as_mut_ptr(), n);
        V::load(t.as_ptr())
    }
    /// # Safety
    /// Eight words must be writable at p.
    #[inline(always)]
    pub unsafe fn store(self, p: *mut u64) {
        (p as *mut V).write_unaligned(self)
    }
    #[inline(always)]
    pub fn xor_and(self, b: V, c: V) -> V {
        self.xor(b.and(c))
    }
    #[inline(always)]
    pub fn shl64<const N: u32>(self) -> V {
        V::by_quarter(|q| self.0[q].shift64(N as i64))
    }
    #[inline(always)]
    pub fn shr64<const N: u32>(self) -> V {
        V::by_quarter(|q| self.0[q].shift64(-(N as i64)))
    }
    #[inline(always)]
    pub fn shl32<const N: u32>(self) -> V {
        V::by_quarter(|q| unsafe { X::of32(vshlq_u32(self.0[q].u32(), vdupq_n_s32(N as i32))) })
    }
    #[inline(always)]
    pub fn ror32<const N: i32>(self) -> V {
        V::by_quarter(|q| self.0[q].ror32::<N>())
    }
    #[inline(always)]
    pub fn ror64<const N: i32>(self) -> V {
        V::by_quarter(|q| self.0[q].ror64::<N>())
    }
    #[inline(always)]
    pub fn clmul<const M: i32>(self, o: V) -> V {
        V::by_quarter(|q| self.0[q].clmul::<M>(o.0[q]))
    }
    #[inline(always)]
    pub fn mask64(self, m: u8) -> V {
        let bit = |i: usize| 0u64.wrapping_sub((m >> i & 1) as u64);
        V::by_quarter(|q| self.0[q].and(X::new(bit(2 * q), bit(2 * q + 1))))
    }
    #[inline(always)]
    pub fn align64<const N: i32>(hi: V, lo: V) -> V {
        let at = |i: usize| if i < 4 { lo.0[i] } else { hi.0[i & 3] };
        V::by_quarter(|q| {
            let i = q + N as usize / 2;
            if N & 1 == 0 {
                at(i)
            } else {
                unsafe { X(vextq_u64::<1>(at(i).0, at(i + 1).0)) }
            }
        })
    }
    #[inline(always)]
    pub fn interleave32(a: V, b: V) -> (V, V) {
        let z = |i: usize| unsafe {
            let (x, y) = (a.0[i / 2].u32(), b.0[i / 2].u32());
            X::of32(if i & 1 == 0 { vzip1q_u32(x, y) } else { vzip2q_u32(x, y) })
        };
        (V::by_quarter(z), V::by_quarter(|q| z(4 + q)))
    }
    #[inline(always)]
    pub fn split32(a: V, b: V) -> (V, V) {
        let pair = |q: usize| {
            if q < 2 {
                (a.0[2 * q].u32(), a.0[2 * q + 1].u32())
            } else {
                (b.0[2 * q - 4].u32(), b.0[2 * q - 3].u32())
            }
        };
        unsafe {
            (
                V::by_quarter(|q| X::of32(vuzp1q_u32(pair(q).0, pair(q).1))),
                V::by_quarter(|q| X::of32(vuzp2q_u32(pair(q).0, pair(q).1))),
            )
        }
    }
    /// # Safety
    /// 24 words must be readable at p.
    #[inline(always)]
    pub unsafe fn load3(p: *const u64) -> [V; 3] {
        // three plain loads and three shuffles cost less than LD3
        let t: [[X; 3]; 4] = std::array::from_fn(|q| {
            let (a, b, c) = (vld1q_u64(p.add(6 * q)), vld1q_u64(p.add(6 * q + 2)), vld1q_u64(p.add(6 * q + 4)));
            [X(vcopyq_laneq_u64::<1, 1>(a, b)), X(vextq_u64::<1>(a, c)), X(vcopyq_laneq_u64::<1, 1>(b, c))]
        });
        std::array::from_fn(|l| V::by_quarter(|q| t[q][l]))
    }
    /// # Safety
    /// 24 words must be writable at p.
    #[inline(always)]
    pub unsafe fn store3([x, y, z]: [V; 3], p: *mut u64) {
        for q in 0..4 {
            let (x, y, z) = (x.0[q].0, y.0[q].0, z.0[q].0);
            vst1q_u64(p.add(6 * q), vzip1q_u64(x, y));
            vst1q_u64(p.add(6 * q + 2), vcopyq_laneq_u64::<1, 1>(z, x));
            vst1q_u64(p.add(6 * q + 4), vzip2q_u64(y, z));
        }
    }
    #[inline(always)]
    pub fn shift_wide(self, n: u32) -> (V, V) {
        (V::by_quarter(|q| self.0[q].shift64(n as i64)), V::by_quarter(|q| self.0[q].shift64(n as i64 - 64)))
    }
    #[inline(always)]
    pub fn fold128(self) -> X {
        self.0[0].xor(self.0[1]).xor(self.0[2].xor(self.0[3]))
    }
    #[inline(always)]
    pub fn zero_lanes32(self, m: V) -> u32 {
        let bits = |q: usize| unsafe {
            vbicq_u32(X::from_halves([1, 2, 4, 8].map(|b| b << (4 * q))).u32(), vtstq_u32(self.0[q].u32(), m.0[q].u32()))
        };
        unsafe { vaddvq_u32(vorrq_u32(vorrq_u32(bits(0), bits(1)), vorrq_u32(bits(2), bits(3)))) }
    }
    pub fn affine(self, m: V) -> V {
        let (x, m) = (self.bytes(), m.bytes());
        Wide::from_bytes(std::array::from_fn(|i| {
            (0..8).fold(0, |s, b| s | ((m[i / 8 * 8 + 7 - b] & x[i]).count_ones() as u8 & 1) << b)
        }))
    }
    #[inline(always)]
    pub fn permute8(self, ix: V) -> V {
        let t = uint8x16x4_t(self.0[0].u8(), self.0[1].u8(), self.0[2].u8(), self.0[3].u8());
        V::by_quarter(|q| unsafe { X::of8(vqtbl4q_u8(t, vandq_u8(ix.0[q].u8(), vdupq_n_u8(63)))) })
    }
}
/// Transposes 4 by 4 lanes of 32 bits.
#[inline(always)]
pub fn transpose4([a, b, c, d]: [X; 4]) -> [X; 4] {
    unsafe {
        let (p, q) = (X::of32(vtrn1q_u32(a.u32(), b.u32())), X::of32(vtrn2q_u32(a.u32(), b.u32())));
        let (r, s) = (X::of32(vtrn1q_u32(c.u32(), d.u32())), X::of32(vtrn2q_u32(c.u32(), d.u32())));
        [p.unpacklo64(r), q.unpacklo64(s), p.unpackhi64(r), q.unpackhi64(s)]
    }
}
/// Transposes 16 by 16 lanes of 32 bits.
#[inline(always)]
pub fn transpose16(x: &mut [V; 16]) {
    let y = *x;
    for i in 0..4 {
        for j in 0..4 {
            let t = transpose4(std::array::from_fn(|k| y[4 * j + k].0[i]));
            for k in 0..4 {
                x[4 * i + k].0[j] = t[k];
            }
        }
    }
}
/// The XOR of t[256 i + byte i of w] over i < 8.
#[inline(always)]
pub fn xor_rows(t: &[[u64; 4]; 2048], w: u64) -> [u64; 4] {
    unsafe {
        let (mut a, mut b) = (vdupq_n_u64(0), 0);
        for i in 0..8 {
            let r = t.get_unchecked(i * 256 + ((w >> (8 * i)) & 255) as usize);
            (a, b) = (veorq_u64(a, vld1q_u64(r.as_ptr())), b ^ r[2]);
        }
        let [x, y] = X(a).words();
        [x, y, b, 0]
    }
}
#[inline(always)]
pub fn prefetch<T>(p: *const T) {
    unsafe { std::arch::asm!("prfm pldl2keep, [{}]", in(reg) p, options(nostack, readonly, preserves_flags)) }
}
