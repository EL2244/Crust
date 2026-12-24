//! Kernels for AArch64 that work on one quarter of a V at a time, so that their values stay in registers.
use crate::simd::*;

std::arch::global_asm!(include_str!("../../../neon/blake3.s"), options(raw));
#[allow(improper_ctypes)]
extern "C" {
    fn b3_half(o: *mut V, k: *const V, m: *const V, t: *const V, len: u32, flags: u32);
    fn b3_full(o: *mut V, k: *const V, m: *const V, t: *const V, len: u32, flags: u32);
}
#[inline(always)]
pub fn compress16(k: &[V; 8], m: &[V; 16], tlo: V, thi: V, lf: u64) -> [V; 16] {
    let mut o = std::mem::MaybeUninit::<[V; 16]>::uninit();
    unsafe {
        b3_full(o.as_mut_ptr() as _, k.as_ptr(), m.as_ptr(), [tlo, thi].as_ptr(), lf as u32, (lf >> 32) as u32);
        o.assume_init()
    }
}
#[inline(always)]
pub fn chain16(k: &mut [V; 8], m: &[V; 16], lf: u64) {
    static ZERO: [u64; 16] = [0; 16];
    unsafe { b3_half(k.as_mut_ptr(), k.as_ptr(), m.as_ptr(), ZERO.as_ptr() as _, lf as u32, (lf >> 32) as u32) }
}

/// The low words of a and b. The compiler may not move this ahead of the sums that give them.
#[inline(always)]
fn low_words(mut a: X, mut b: X) -> X {
    unsafe { std::arch::asm!("/* {0:v} {1:v} */", inout(vreg) a.0, inout(vreg) b.0, options(pure, nomem, nostack)) };
    a.unpacklo64(b)
}
/// A constant t of K, with mu = floor(t x^64 / P). The high word of h mu is the quotient of h t by P (Barrett's method).
#[derive(Clone, Copy)]
pub struct Factor(X, X);
impl Factor {
    #[inline(always)]
    pub fn pack(t: u64) -> X {
        X::new(t, t ^ t >> 60 ^ t >> 61 ^ t >> 63)
    }
    #[inline(always)]
    pub fn unpack(mut x: X) -> Factor {
        let mut y = x.shuffle32::<0x4e>();
        // keeps the compiler from spreading the words over four registers
        unsafe { std::arch::asm!("/* {0:v} {1:v} */", inout(vreg) x.0, inout(vreg) y.0, options(pure, nomem, nostack)) };
        Factor(x, y)
    }
    #[inline(always)]
    pub fn times(self, h: X) -> X {
        if cfg!(feature = "no-clmul") {
            return reduce2(h.clmul::<0>(self.0), h.clmul::<0x11>(self.1));
        }
        let r = X::splat(0x1b);
        let (q0, q1) = (h.clmul::<0>(self.1), h.clmul::<0x11>(self.0));
        low_words(h.clmul::<0>(self.0).xor(q0.clmul::<0x11>(r)), h.clmul::<0x11>(self.1).xor(q1.clmul::<0x11>(r)))
    }
    #[inline(always)]
    pub fn butterfly(self, l: &mut X, h: &mut X) {
        *l = l.xor(self.times(*h));
        *h = h.xor(*l);
    }
}
/// The digests in the lanes of eight vectors.
#[inline(always)]
pub fn digests16(o: &[V]) -> [[u64; 4]; 16] {
    let mut d = [[X::zero(); 2]; 16];
    for j in 0..4 {
        for i in 0..2 {
            let t = transpose4(std::array::from_fn(|k| o[4 * i + k].0[j]));
            for k in 0..4 {
                d[4 * j + k][i] = t[k];
            }
        }
    }
    unsafe { std::mem::transmute(d) }
}
/// Reduces two products in K.
#[inline(always)]
pub fn reduce2(even: X, odd: X) -> X {
    if cfg!(feature = "no-clmul") {
        let h = even.unpackhi64(odd);
        let h = h.xor3(h.shr64::<60>(), h.shr64::<61>());
        let h = h.xor(h.shl64::<1>());
        return even.unpacklo64(odd).xor3(h, h.shl64::<3>());
    }
    let r = X::splat(0x1b);
    let (a, b) = (even.clmul::<0x11>(r), odd.clmul::<0x11>(r));
    low_words(even.xor(a).xor(a.clmul::<0x11>(r)), odd.xor(b).xor(b.clmul::<0x11>(r)))
}
/// Adds T s to the message halves m, for one 8 by 8 block of T in its 27 sums t, and the salts s of 16 lanes.
#[inline(never)]
pub fn hankel_add(t: &[V; 27], s: &[[V; 8]; 2], m: &mut [V; 16]) {
    /// The products for even lanes, then for odd ones.
    #[inline(always)]
    fn four(t: &[V], s: [X; 4]) -> [[X; 2]; 4] {
        let times = |x: X, i: usize| [x.clmul::<0>(t[i].0[0]), x.clmul::<0x11>(t[i].0[0])];
        let two = |x: X, y: X, i: usize| {
            let p = times(x.xor(y), i);
            [add(p, times(x, i + 1)), add(p, times(y, i + 2))]
        };
        let (p, q, r) = (two(s[0].xor(s[2]), s[1].xor(s[3]), 0), two(s[0], s[1], 3), two(s[2], s[3], 6));
        [add(p[0], q[0]), add(p[1], q[1]), add(p[0], r[0]), add(p[1], r[1])]
    }
    #[inline(always)]
    fn add(a: [X; 2], b: [X; 2]) -> [X; 2] {
        [a[0].xor(b[0]), a[1].xor(b[1])]
    }
    for j in 0..4 {
        let mut w = [[X::zero(); 8]; 2];
        for h in 0..2 {
            let s = |i: usize| s[j / 2][i].0[j % 2 * 2 + h];
            let p = four(t, std::array::from_fn(|i| s(i).xor(s(4 + i))));
            for u in 0..2 {
                let e = four(&t[9 + 9 * u..], std::array::from_fn(|i| s(4 * u + i)));
                for i in 0..4 {
                    let [even, odd] = add(p[i], e[i]);
                    w[h][4 * u + i] = reduce2(even, odd);
                }
            }
        }
        for i in 0..8 {
            let (lo, hi) = X::split32(w[0][i], w[1][i]);
            (m[2 * i].0[j], m[2 * i + 1].0[j]) = (m[2 * i].0[j].xor(lo), m[2 * i + 1].0[j].xor(hi));
        }
    }
}
/// One compression, in the integer unit, where a chain of single compressions runs faster.
#[inline(always)]
pub fn compress64(k: &[u64; 4], m: &[u64; 8], t: u64, lf: u64) -> [[u64; 4]; 2] {
    use crate::hash::{GI, IVW, SCHED};
    let (m, h): ([u32; 16], [u32; 8]) = unsafe { (std::mem::transmute(*m), std::mem::transmute(*k)) };
    let mut v: [u32; 16] = unsafe { std::mem::transmute([k[0], k[1], k[2], k[3], IVW[0], IVW[1], t, lf]) };
    macro_rules! half {
        ($r:expr, $o:expr, $u:expr, $s:expr, $t:expr) => {
            for g in $o..$o + 4 {
                let [a, b, c, d] = GI[g];
                v[a] = v[a].wrapping_add(v[b]).wrapping_add(m[SCHED[$r][2 * g + $u]]);
                v[d] = (v[d] ^ v[a]).rotate_right($s);
                v[c] = v[c].wrapping_add(v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right($t);
            }
        };
    }
    macro_rules! round {
        ($($r:expr),*) => { $( half!($r, 0, 0, 16, 12); half!($r, 0, 1, 8, 7); half!($r, 4, 0, 16, 12); half!($r, 4, 1, 8, 7); )* };
    }
    round!(0, 1, 2, 3, 4, 5, 6);
    let o: [u32; 16] = std::array::from_fn(|i| if i < 8 { v[i] ^ v[i + 8] } else { v[i] ^ h[i - 8] });
    unsafe { std::mem::transmute(o) }
}
