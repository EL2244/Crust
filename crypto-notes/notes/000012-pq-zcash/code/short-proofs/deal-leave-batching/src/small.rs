//! The small field K = GF(2^16) = GF(2^8)[z]/(z^2 + z + lambda), its additive FFT on 64 columns at once,
//! bit transpositions, and F2-linear maps from bits to F.
//! An element is a u16: bit u is its coordinate at beta_u. The low byte lies in the AES field, and z = omega_256.
use crate::large::V3;
use prover::field::{kmul, omega, F};
use std::arch::x86_64::*;
use std::sync::OnceLock;

pub type V = __m512i;
/// 64 elements of K: their low bytes and their high bytes.
pub type Kv = [V; 2];
pub const Z: V = unsafe { std::mem::zeroed() };

pub struct Tables {
    /// beta_u as an element of GF(2^64), hence of F
    pub beta: [u64; 16],
    /// the dual basis, Tr(theta_u beta_v) = [u = v]
    pub theta: [u16; 16],
    pub lambda: u8,
    /// omega_x for x < 2^16
    pub om: Vec<u16>,
    /// multipliers for omega_x, x even, indexed by x / 2
    tw: Vec<Tw>,
}
/// The four byte multipliers of a constant t0 + t1 z, each repeated four times.
#[derive(Clone, Copy)]
pub struct Tw([u32; 4]);

pub fn mul8(a: u8, b: u8) -> u8 {
    unsafe { _mm_cvtsi128_si32(_mm_gf2p8mul_epi8(_mm_cvtsi32_si128(a as i32), _mm_cvtsi32_si128(b as i32))) as u8 }
}
fn mul_with(l: u8, a: u16, b: u16) -> u16 {
    let (a0, a1, b0, b1) = (a as u8, (a >> 8) as u8, b as u8, (b >> 8) as u8);
    (mul8(a0, b0) ^ mul8(l, mul8(a1, b1))) as u16 | ((mul8(a0 ^ a1, b0 ^ b1) ^ mul8(a0, b0)) as u16) << 8
}
fn tw_with(l: u8, t: u16) -> Tw {
    let (t0, t1) = (t as u8, (t >> 8) as u8);
    Tw([t0, mul8(l, t1), t1, t0 ^ t1].map(|b| b as u32 * 0x01010101))
}
fn span(beta: &[u64; 16], a: u16) -> u64 {
    (0..16).filter(|u| a >> u & 1 == 1).fold(0, |s, u| s ^ beta[u])
}

pub fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let pw = |g: u64, n: usize| (0..n).fold(1, |s, _| kmul(s, g));
        let g = (2..256).map(omega).find(|&g| pw(g, 8) ^ pw(g, 4) ^ pw(g, 3) ^ g ^ 1 == 0).unwrap();
        let beta: [u64; 16] = std::array::from_fn(|u| kmul(pw(g, u % 8), if u < 8 { 1 } else { omega(256) }));
        let coord: std::collections::HashMap<u64, u16> = (0..=65535u16).map(|a| (span(&beta, a), a)).collect();
        let basis: Vec<u16> = (0..16).map(|i| coord[&omega(1 << i)]).collect();
        let mut om = vec![0u16; 1 << 16];
        for x in 1..1usize << 16 {
            om[x] = om[x & (x - 1)] ^ basis[x.trailing_zeros() as usize];
        }
        let lambda = om[128] as u8;
        let tr = |mut a: u16| {
            let mut s = 0;
            for _ in 0..16 {
                s ^= a;
                a = mul_with(lambda, a, a);
            }
            s
        };
        let mut theta = [0u16; 16];
        let rows: Vec<u16> =
            (0..16).map(|i| (0..16).fold(0, |w, u| w | tr(mul_with(lambda, 1 << i, 1 << u)) << u)).collect();
        for a in 1..=65535u16 {
            let w = (0..16).filter(|i| a >> i & 1 == 1).fold(0, |s, i| s ^ rows[i]);
            if w.is_power_of_two() {
                theta[w.trailing_zeros() as usize] = a;
            }
        }
        let tw = (0..1 << 15).map(|i| tw_with(lambda, om[2 * i])).collect();
        Tables { beta, theta, lambda, om, tw }
    })
}
pub fn mul16(a: u16, b: u16) -> u16 {
    mul_with(tables().lambda, a, b)
}
pub fn inv16(a: u16) -> u16 {
    let (mut r, mut s) = (1, a);
    for _ in 1..16 {
        s = mul16(s, s);
        r = mul16(r, s);
    }
    r
}
pub fn trace16(mut a: u16) -> u16 {
    let mut s = 0;
    for _ in 0..16 {
        s ^= a;
        a = mul16(a, a);
    }
    s
}
/// K as a subfield of GF(2^64)
pub fn embed(a: u16) -> u64 {
    span(&tables().beta, a)
}
pub fn tw(t: u16) -> Tw {
    tw_with(tables().lambda, t)
}

#[inline(always)]
pub unsafe fn x2(a: V, b: V) -> V {
    _mm512_xor_si512(a, b)
}
#[inline(always)]
pub unsafe fn x3(a: V, b: V, c: V) -> V {
    _mm512_ternarylogic_epi64(a, b, c, 0x96)
}
#[inline(always)]
pub unsafe fn ld(p: *const u8) -> V {
    _mm512_loadu_si512(p as *const _)
}
#[inline(always)]
pub unsafe fn st(p: *mut u8, a: V) {
    _mm512_storeu_si512(p as *mut _, a)
}
#[inline(always)]
pub unsafe fn gm(a: V, b: V) -> V {
    _mm512_gf2p8mul_epi8(a, b)
}
#[inline(always)]
pub unsafe fn kadd(a: Kv, b: Kv) -> Kv {
    [x2(a[0], b[0]), x2(a[1], b[1])]
}
#[inline(always)]
unsafe fn wide(t: &Tw) -> [V; 4] {
    t.0.map(|w| _mm512_set1_epi32(w as i32))
}
/// u + t v. With SUB the constant lies in GF(2^8), and with ONE only the low bytes are in use.
#[inline(always)]
unsafe fn mad<const SUB: bool, const ONE: bool>(u: Kv, t: &[V; 4], v: Kv) -> Kv {
    if ONE {
        [x2(u[0], gm(v[0], t[0])), u[1]]
    } else if SUB {
        [x2(u[0], gm(v[0], t[0])), x2(u[1], gm(v[1], t[0]))]
    } else {
        [x3(u[0], gm(v[0], t[0]), gm(v[1], t[1])), x3(u[1], gm(v[0], t[2]), gm(v[1], t[3]))]
    }
}
#[inline(always)]
pub unsafe fn kmad(u: Kv, t: &Tw, v: Kv) -> Kv {
    mad::<false, false>(u, &wide(t), v)
}
#[inline(always)]
unsafe fn get<const ONE: bool>(p: *const Kv) -> Kv {
    if ONE { [(*p)[0], Z] } else { *p }
}
#[inline(always)]
unsafe fn put<const ONE: bool>(p: *mut Kv, a: Kv) {
    if ONE { (*p)[0] = a[0] } else { *p = a }
}
#[inline(always)]
unsafe fn twx(t: &Tables, x: usize) -> [V; 4] {
    wide(t.tw.get_unchecked(x >> 1))
}

/// One layer on the block of 2^lg points from x0, or its inverse.
#[inline(always)]
unsafe fn layer<const SUB: bool, const ONE: bool, const INV: bool>(t: &Tables, a: *mut Kv, lg: usize, x0: usize) {
    let h = 1 << (lg - 1);
    let w = twx(t, x0 >> (lg - 1));
    for j in 0..h {
        let (u, v) = (get::<ONE>(a.add(j)), get::<ONE>(a.add(j + h)));
        let (u, v) = if INV {
            let v = kadd(u, v);
            (mad::<SUB, ONE>(u, &w, v), v)
        } else {
            let u = mad::<SUB, ONE>(u, &w, v);
            (u, kadd(u, v))
        };
        put::<ONE>(a.add(j), u);
        put::<ONE>(a.add(j + h), v);
    }
}
/// Two layers in one pass.
#[inline(always)]
unsafe fn layer2<const SUB: bool, const ONE: bool>(t: &Tables, a: *mut Kv, lg: usize, x0: usize) {
    let q = 1 << (lg - 2);
    let (w, w0, w1) = (twx(t, x0 >> (lg - 1)), twx(t, x0 >> (lg - 2)), twx(t, (x0 >> (lg - 2)) + 2));
    for j in 0..q {
        let p = a.add(j);
        let (a0, a1, a2, a3) =
            (get::<ONE>(p), get::<ONE>(p.add(q)), get::<ONE>(p.add(2 * q)), get::<ONE>(p.add(3 * q)));
        let (b0, b1) = (mad::<SUB, ONE>(a0, &w, a2), mad::<SUB, ONE>(a1, &w, a3));
        let (b2, b3) = (kadd(b0, a2), kadd(b1, a3));
        let (c0, c2) = (mad::<SUB, ONE>(b0, &w0, b1), mad::<SUB, ONE>(b2, &w1, b3));
        put::<ONE>(p, c0);
        put::<ONE>(p.add(q), kadd(c0, b1));
        put::<ONE>(p.add(2 * q), c2);
        put::<ONE>(p.add(3 * q), kadd(c2, b3));
    }
}
/// Layers start - 1 down to stop of the FFT from coefficients at chi_p to values on the 2^lg points from x0.
pub unsafe fn fft<const ONE: bool>(a: *mut Kv, lg: usize, start: usize, x0: usize, stop: usize) {
    let (t, n, mut l) = (tables(), 1usize << lg, start);
    while l > stop {
        let s = if l - stop >= 2 { 2 } else { 1 };
        let sub = (x0 + n - 1) >> (l - s) < 256;
        for b in (0..n).step_by(1 << l) {
            let (p, x) = (a.add(b), x0 + b);
            match (s, sub) {
                (2, true) => layer2::<true, ONE>(t, p, l, x),
                (2, false) => layer2::<false, ONE>(t, p, l, x),
                (_, true) => layer::<true, ONE, false>(t, p, l, x),
                _ => layer::<false, ONE, false>(t, p, l, x),
            }
        }
        l -= s;
    }
}
/// Inverse layers start to lg - 1, on the first 2^lg points.
pub unsafe fn ifft<const ONE: bool>(a: *mut Kv, lg: usize, start: usize) {
    let (t, n) = (tables(), 1usize << lg);
    for l in start + 1..=lg {
        let sub = (n - 1) >> (l - 1) < 256;
        for b in (0..n).step_by(1 << l) {
            if sub { layer::<true, ONE, true>(t, a.add(b), l, b) } else { layer::<false, ONE, true>(t, a.add(b), l, b) }
        }
    }
}
/// Reduces 2^lg coefficients to the 2^stop that give the values on the first 2^stop points from x0.
pub unsafe fn descend(a: *mut Kv, lg: usize, x0: usize, stop: usize) {
    for l in (stop..lg).rev() {
        assert!(x0 >> l < 256);
        let (h, w) = (1 << l, twx(tables(), x0 >> l));
        for j in 0..h {
            *a.add(j) = mad::<true, false>(*a.add(j), &w, *a.add(j + h));
        }
    }
}
/// The upper seven layers of the level-0 encoding of 64 rows, whose symbols vanish from index 256 * used on. fill(p,
/// out) gives the 16 symbols from p.
/// On stratum o the message restricts to a polynomial of degree below 256. f(j, a) gets its coefficient j at a[o].
pub unsafe fn encode_upper(used: usize, fill: &dyn Fn(usize, &mut [Kv; 16]), f: &mut dyn FnMut(usize, &[Kv])) {
    let (mut part, mut a, mut s) = (vec![[Z; 2]; 16 * 129], vec![[Z; 2]; 256], [[Z; 2]; 16]);
    for j0 in (0..256).step_by(16) {
        for h in 0..used {
            fill(256 * h + j0, &mut s);
            for j in 0..16 {
                part[129 * j + h] = s[j];
            }
        }
        for j in 0..16 {
            for x0 in [0, 128] {
                a[x0..x0 + 128].copy_from_slice(&part[129 * j..][..128]);
                fft::<false>(a.as_mut_ptr().add(x0), 7, 7, x0, 0);
            }
            f(j0 + j, &a);
        }
    }
    for v in [&mut part[..], &mut a, &mut s] {
        crate::prims::erase(v);
    }
}
/// The multipliers for chi_j(omega_x), at index xs.len() * j + i for x = xs[i] and j < 256
pub fn low_weights(xs: &[usize]) -> Vec<[u8; 4]> {
    let t = tables();
    let mut w = vec![1u16; 256 * xs.len()];
    for j in 1..256usize {
        let b = j.ilog2() as usize;
        for (i, x) in xs.iter().enumerate() {
            w[xs.len() * j + i] = mul16(w[xs.len() * (j - (1 << b)) + i], t.om[x >> b]);
        }
    }
    w.iter().map(|w| tw(*w).0.map(|b| b as u8)).collect()
}
#[inline(always)]
pub unsafe fn kmad8(u: Kv, t: &[u8; 4], v: Kv) -> Kv {
    mad::<false, false>(u, &t.map(|b| _mm512_set1_epi8(b as i8)), v)
}
/// The transpose: for each p < 2^15, f gets the sum over strata o of val[o] chi_p(omega_{xs[o]}), where xs[o] lies in
/// stratum o and w = low_weights(xs).
pub unsafe fn encode_transposed(w: &[[u8; 4]], val: &[Kv], mut f: impl FnMut(usize, Kv)) {
    let (t, mut a) = (tables(), [[Z; 2]; 256]);
    for (j, w) in w.chunks(val.len()).enumerate() {
        a.fill([Z; 2]);
        for ((a, w), v) in a.iter_mut().zip(w).zip(val) {
            *a = kmad8([Z; 2], w, *v);
        }
        for l in 0..7 {
            let h = 1 << l;
            for b in (0..256).step_by(2 * h) {
                let w = twx(t, b >> l);
                for i in b..b + h {
                    let s = kadd(a[i], a[i + h]);
                    a[i + h] = mad::<true, false>(a[i + h], &w, s);
                    a[i] = s;
                }
            }
        }
        for h in 0..128 {
            f(256 * h + j, kadd(a[h], a[h + 128]));
        }
    }
}

const fn perm(kind: usize) -> V {
    let mut t = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = match kind {
            0 => 8 * (i % 8) + i / 8,
            1 => 8 * (7 - i % 8) + i / 8,
            2 => i ^ 7,
            _ => 8 * (i % 16 / 2) + 2 * (i / 16) + i % 2,
        } as u8;
        i += 1;
    }
    unsafe { std::mem::transmute(t) }
}
const ID: i64 = 0x8040201008040201u64 as i64;
/// Transposes the 8 x 8 bit matrix in each quadword: bit i of byte k goes to bit k of byte i.
#[inline(always)]
pub unsafe fn flip8(x: V) -> V {
    _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(ID), _mm512_shuffle_epi8(x, const { perm(2) }))
}
/// Bit a of quadword u goes to bit u of byte a.
#[inline(always)]
pub unsafe fn bits_to_bytes(x: V) -> V {
    _mm512_gf2p8affine_epi64_epi8::<0>(_mm512_set1_epi64(ID), _mm512_permutexvar_epi8(const { perm(1) }, x))
}
/// Bit u of byte a goes to bit a of quadword u.
#[inline(always)]
pub unsafe fn bytes_to_bits(x: V) -> V {
    _mm512_permutexvar_epi8(const { perm(0) }, flip8(x))
}
/// Transposes an 8 x 8 matrix of quadwords.
#[inline(always)]
pub unsafe fn flip64(x: [V; 8]) -> [V; 8] {
    let a: [V; 8] = std::array::from_fn(|i| {
        if i % 2 == 0 { _mm512_unpacklo_epi64(x[i], x[i + 1]) } else { _mm512_unpackhi_epi64(x[i - 1], x[i]) }
    });
    let b: [V; 8] = std::array::from_fn(|i| {
        let (p, q) = (a[i & !2], a[i | 2]);
        if i & 2 == 0 { _mm512_shuffle_i64x2(p, q, 0x88) } else { _mm512_shuffle_i64x2(p, q, 0xdd) }
    });
    std::array::from_fn(|i| {
        let (p, q) = (b[i & 3], b[i | 4]);
        if i & 4 == 0 { _mm512_shuffle_i64x2(p, q, 0x88) } else { _mm512_shuffle_i64x2(p, q, 0xdd) }
    })
}
/// The GFNI matrix of the map on bytes that sends bit k to img(k).
pub fn matrix(img: impl Fn(usize) -> u8) -> u64 {
    (0..8).fold(0, |a, k| (0..8).fold(a, |a, i| a | ((img(k) >> i & 1) as u64) << (8 * (7 - i) + k)))
}
/// An F2-linear map on K, applied to 64 elements.
pub struct KMap([u64; 4]);
impl KMap {
    pub fn new(img: impl Fn(usize) -> u16) -> KMap {
        KMap([
            matrix(|k| img(k) as u8),
            matrix(|k| img(k + 8) as u8),
            matrix(|k| (img(k) >> 8) as u8),
            matrix(|k| (img(k + 8) >> 8) as u8),
        ])
    }
    #[inline(always)]
    pub unsafe fn apply(&self, x: Kv) -> Kv {
        let f = |i: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x[i % 2], _mm512_set1_epi64(self.0[i] as i64));
        [x2(f(0), f(1)), x2(f(2), f(3))]
    }
}
/// The F2-linear map that sends bit i of byte j of a column to img[8 j + i] in F.
pub struct BitMap(Vec<[V; 3]>);
impl BitMap {
    pub fn new(img: &[F]) -> BitMap {
        assert!(img.len() % 16 == 0);
        BitMap(
            img.chunks(8)
                .map(|c| unsafe {
                    crate::large::pack(c).map(|x| {
                        _mm512_gf2p8affine_epi64_epi8::<0>(
                            _mm512_set1_epi64(0x0102040810204080),
                            _mm512_permutexvar_epi8(const { perm(1) }, x),
                        )
                    })
                })
                .collect(),
        )
    }
    /// 64 columns, whose bytes j lie at lo + j * stride (32 columns) and hi + j * stride. Vector t of the result holds
    /// byte t of the images.
    #[inline(always)]
    unsafe fn run<const SORT: bool>(&self, lo: *const u8, hi: *const u8, stride: usize) -> [V; 24] {
        let mut s = [Z; 24];
        let m = self.0.as_ptr() as *const i64;
        let col = |j: usize| {
            _mm_prefetch::<_MM_HINT_T1>(lo.wrapping_add(j * stride + 128) as _);
            let x = _mm512_inserti64x4::<1>(
                _mm512_castsi256_si512(_mm256_loadu_si256(lo.add(j * stride) as _)),
                _mm256_loadu_si256(hi.add(j * stride) as _),
            );
            if SORT { _mm512_permutexvar_epi8(const { perm(3) }, x) } else { x }
        };
        for j in (0..self.0.len()).step_by(2) {
            let (x, y, p) = (col(j), col(j + 1), m.add(24 * j));
            for t in 0..24 {
                s[t] = x3(
                    s[t],
                    _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_set1_epi64(*p.add(t))),
                    _mm512_gf2p8affine_epi64_epi8::<0>(y, _mm512_set1_epi64(*p.add(24 + t))),
                );
            }
        }
        s
    }
    #[inline(never)]
    pub unsafe fn bytes(&self, lo: *const u8, hi: *const u8, stride: usize) -> [V; 24] {
        self.run::<false>(lo, hi, stride)
    }
    /// The images of 64 adjacent columns, as elements of F.
    #[inline(never)]
    pub unsafe fn elements(&self, p: *const u8, stride: usize) -> [V3; 8] {
        let s = self.run::<true>(p, p.add(32), stride);
        let mut o = [[Z; 3]; 8];
        for k in 0..3 {
            let a = &s[8 * k..8 * k + 8];
            let b: [V; 8] = std::array::from_fn(|i| {
                let (p, q) = (a[2 * (i % 4)], a[2 * (i % 4) + 1]);
                if i < 4 { _mm512_unpacklo_epi8(p, q) } else { _mm512_unpackhi_epi8(p, q) }
            });
            let c: [V; 8] = std::array::from_fn(|i| {
                let j = i / 4 * 4 + 2 * (i % 2);
                if i & 2 == 0 { _mm512_unpacklo_epi16(b[j], b[j + 1]) } else { _mm512_unpackhi_epi16(b[j], b[j + 1]) }
            });
            for i in 0..8 {
                let j = i & 6;
                o[i][k] = if i & 1 == 0 {
                    _mm512_unpacklo_epi32(c[j], c[j + 1])
                } else {
                    _mm512_unpackhi_epi32(c[j], c[j + 1])
                };
            }
        }
        o
    }
}
/// dst ^= src
pub fn xor_into(dst: &mut [u8], src: &[u8]) {
    assert_eq!(dst.len(), src.len());
    for (d, s) in dst.iter_mut().zip(src) {
        *d ^= s;
    }
}
