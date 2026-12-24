//! Reed-Solomon encoding over K with byte multiplications (GFNI).
//!
//! The first 8, 16 and 32 elements of the Cantor basis span the subfields GF(2^8), GF(2^16) and GF(2^32). We move words to the
//! basis g^i e_j, where g generates the AES field and e_j = b8^j0 b16^j1 b32^j2 for the Cantor elements b8, b16, b32. Byte j of a
//! word is then its coordinate at e_j, and multiplying by a twiddle from one of the three subfields takes 1, 2 or 4 byte products.
use crate::field::{cantor, kmul, omega};
use std::arch::x86_64::*;
use std::sync::OnceLock;

pub type V = __m512i;

/// A twiddle t: byte j of m[r] is the coordinate at e_j of t e_(j xor r).
#[derive(Clone, Copy, Default)]
#[repr(C, align(32))]
pub struct Twiddle(pub [u64; 4]);

impl std::ops::BitXor for Twiddle {
    type Output = Twiddle;
    #[inline(always)]
    fn bitxor(self, o: Twiddle) -> Twiddle {
        Twiddle([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1], self.0[2] ^ o.0[2], self.0[3] ^ o.0[3]])
    }
}

pub struct Tower {
    /// powers g^0..g^7 of the generator of the AES field inside K
    pub aes: [u64; 8],
    /// twiddles of the points 0..4096 and of their multiples of 4096
    low: Vec<Twiddle>,
    high: Vec<Twiddle>,
    /// bit matrices into and out of the tower basis, and the byte transposes that feed them
    into: [V; 8],
    from: [V; 8],
    pub transpose: [V; 8],
    /// byte j goes to byte j xor r, for r = 1, 2, 3
    pub swap: [V; 3],
}

pub fn bytes(f: impl Fn(usize) -> u8) -> V {
    unsafe { std::mem::transmute::<[u8; 64], V>(std::array::from_fn(f)) }
}

fn kpow(a: u64, e: usize) -> u64 {
    (0..e).fold(1, |s, _| kmul(s, a))
}

pub fn tower() -> &'static Tower {
    static T: OnceLock<Tower> = OnceLock::new();
    T.get_or_init(|| {
        let cb = cantor();
        let g = (2..256).map(omega).find(|&a| kpow(a, 8) ^ kpow(a, 4) ^ kpow(a, 3) ^ a ^ 1 == 0).unwrap();
        let pick = |i: usize, b: usize| if i & b != 0 { cb[b] } else { 1 };
        let basis: [u64; 64] = std::array::from_fn(|i| kmul(kmul(kpow(g, i & 7), pick(i, 8)), kmul(pick(i, 16), pick(i, 32))));
        // coords[k] = the coordinates of x^k in the new basis
        let (mut q, mut coords): ([u64; 64], [u64; 64]) = (basis, std::array::from_fn(|i| 1 << i));
        for b in 0..64 {
            let p = (b..64).find(|&p| q[p] >> b & 1 == 1).unwrap();
            q.swap(p, b);
            coords.swap(p, b);
            for i in 0..64 {
                if i != b && q[i] >> b & 1 == 1 {
                    q[i] ^= q[b];
                    coords[i] ^= coords[b];
                }
            }
        }
        // lane j of matrix r maps input byte j xor r to output byte j; row i of a GFNI matrix is byte 7 - i
        let matrix = |m: &[u64; 64], r: usize| {
            bytes(|n| {
                let (j, i) = (n / 8, 7 - n % 8);
                (0..8).fold(0, |a, k| a | ((m[8 * (j ^ r) + k] >> (8 * j + i) & 1) as u8) << k)
            })
        };
        let conv = |x: u64| (0..64).filter(|k| x >> k & 1 == 1).fold(0, |y, k| y ^ coords[k]);
        let unit: Vec<Twiddle> = (0..24)
            .map(|i| {
                Twiddle(std::array::from_fn(|r| {
                    (0..8).fold(0, |m, j| m | conv(kmul(cb[i], basis[8 * (j ^ r)])) & 255 << (8 * j))
                }))
            })
            .collect();
        let table = |o: usize| {
            let mut t = vec![Twiddle::default(); 4096];
            for i in 1..4096usize {
                t[i] = t[i & (i - 1)] ^ unit[o + i.trailing_zeros() as usize];
            }
            t
        };
        Tower {
            aes: std::array::from_fn(|i| kpow(g, i)),
            low: table(0),
            high: table(12),
            into: std::array::from_fn(|r| matrix(&coords, r)),
            from: std::array::from_fn(|r| matrix(&basis, r)),
            transpose: std::array::from_fn(|r| bytes(|n| (8 * (n % 8) + (n / 8 ^ r)) as u8)),
            swap: std::array::from_fn(|r| bytes(|n| ((n ^ (r + 1)) & 15) as u8)),
        }
    })
}

#[inline(always)]
pub fn xor(a: V, b: V) -> V {
    unsafe { _mm512_xor_si512(a, b) }
}
#[inline(always)]
pub fn xor3(a: V, b: V, c: V) -> V {
    unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
}
#[inline(always)]
pub fn splat(x: u64) -> V {
    unsafe { _mm512_set1_epi64(x as i64) }
}
#[inline(always)]
pub fn zero() -> V {
    unsafe { _mm512_setzero_si512() }
}
/// products of bytes in the AES field
#[inline(always)]
pub fn gmul(a: V, b: V) -> V {
    unsafe { _mm512_gf2p8mul_epi8(a, b) }
}
/// each byte of x times the bit matrix in its 64-bit lane of m
#[inline(always)]
pub fn affine(x: V, m: V) -> V {
    unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(x, m) }
}
/// byte i of the result is byte ix[i] of x
#[inline(always)]
pub fn permute(ix: V, x: V) -> V {
    unsafe { _mm512_permutexvar_epi8(ix, x) }
}

impl Tower {
    /// the twiddle of the point omega(x), x < 2^24
    #[inline(always)]
    pub fn at(&self, x: u64) -> Twiddle {
        unsafe { *self.low.get_unchecked(x as usize & 4095) ^ *self.high.get_unchecked((x >> 12) as usize & 4095) }
    }
    /// omega(x) for x < 256, as a byte of the AES field in all places
    #[inline(always)]
    pub fn byte(&self, x: usize) -> V {
        splat(self.low[x].0[0])
    }
    /// A change of basis on eight words. The result is transposed: lane j holds byte j of all eight.
    #[inline(always)]
    fn convert(&self, x: V, m: &[V; 8]) -> V {
        let f = |r: usize| affine(permute(self.transpose[r], x), m[r]);
        xor3(xor3(f(0), f(1), f(2)), xor3(f(3), f(4), f(5)), xor(f(6), f(7)))
    }
    #[inline(always)]
    pub fn enter(&self, x: V) -> V {
        permute(self.transpose[0], self.convert(x, &self.into))
    }
    #[inline(always)]
    pub fn leave(&self, x: V) -> V {
        permute(self.transpose[0], self.convert(x, &self.from))
    }
    /// as leave, with lane j holding byte j of the eight words
    #[inline(always)]
    pub fn leave_transposed(&self, x: V) -> V {
        self.convert(x, &self.from)
    }
}

/// One butterfly, l += t h and h += l, for a twiddle in GF(2^(8 N)).
#[inline(always)]
pub fn butterfly<const N: usize>(l: &mut V, h: &mut V, t: &[V; 4], swap: &[V; 3]) {
    unsafe {
        let p = |r: usize| gmul(_mm512_shuffle_epi8(*h, swap[r - 1]), t[r]);
        *l = match N {
            1 => xor(*l, gmul(*h, t[0])),
            2 => xor3(*l, gmul(*h, t[0]), p(1)),
            _ => xor3(xor3(*l, gmul(*h, t[0]), p(1)), p(2), p(3)),
        };
        *h = xor(*h, *l);
    }
}

#[inline(always)]
pub fn spread(t: Twiddle) -> [V; 4] {
    [splat(t.0[0]), splat(t.0[1]), splat(t.0[2]), splat(t.0[3])]
}

/// Three layers on eight registers; t holds the 1 + 2 + 4 twiddles from the top layer down.
#[inline(always)]
pub fn radix8<const N: usize>(a: &mut [V; 8], t: &[[V; 4]; 7], swap: &[V; 3]) {
    macro_rules! b {
        ($($i:literal $j:literal $k:literal),*) => { $({
            let (mut l, mut h) = (a[$i], a[$j]);
            butterfly::<N>(&mut l, &mut h, &t[$k], swap);
            (a[$i], a[$j]) = (l, h);
        })* };
    }
    b!(0 4 0, 1 5 0, 2 6 0, 3 7 0, 0 2 1, 1 3 1, 4 6 2, 5 7 2, 0 1 3, 2 3 4, 4 5 5, 6 7 6);
}
