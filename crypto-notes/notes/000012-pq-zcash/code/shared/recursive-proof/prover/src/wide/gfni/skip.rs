//! The bit constraints as polynomials in the skipped variable Z, on bytes (W2 and W3), and their values at the challenge z.
//!
//! A register holds one 32-bit half-word for both values of u_0 at one point Z: bit b for u_0 is byte 32 u_0 + (b xor 7).
//! On the 256 points of the domain, a byte holds eight *planes*: the bits of the blocks with delta = 2e + i and n, in bit
//! 7 - (4 i + n). Off the domain, a pair of bytes holds the two coefficients in GF(2^8) of a line through two points.
use super::tower::*;
use crate::field::*;
use crate::hash::IV;
use crate::wide::table::{prefetch, Tiles};
use crate::wide::triple::*;
use crate::wide::weights::Weights;
use std::arch::x86_64::*;
use std::sync::OnceLock;

/// The products phi_i phi_j, i < j, span a space with this basis.
const CROSS: [u64; 4] = [0xe7f77f8fe6792b94, 0xe998ef1f07ea10a, 0xf0a7c7e1318d569c, 0x447175c8e9f2810a];
/// Strides of a half-word off the domain (16 groups of 16 registers, padded) and on it (128 registers).
const OFF: usize = 273;
const ON: usize = 129;

struct Tables {
    /// planes to the two coefficients of the line through the points 2e and 2e + 1: low[e], and high
    low: [u64; 128],
    high: u64,
    /// planes to the sums of pairs (for i = 0, 1), and products of such sums to coordinates in CROSS
    pairs: [u64; 4],
    /// rotations by 16, 12, 8, 7 and 31; copies of bits 24 to 30
    rotate: [V; 5],
    copy: [V; 7],
}

/// The GFNI matrix that sends input bit k to im[k].
fn matrix(im: [u8; 8]) -> u64 {
    (0..64).fold(0, |m, n| m | ((im[n % 8] >> (7 - n / 8) & 1) as u64) << n)
}
/// The coordinates of x in the given basis.
fn coords(basis: &[u64], x: u64) -> u8 {
    let span = |v: usize| (0..basis.len()).filter(|i| v >> i & 1 == 1).fold(0, |s, i| s ^ basis[i]);
    (0..1 << basis.len()).find(|&v| span(v) == x).unwrap() as u8
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let aes = &tower().aes;
        let embed = |f: &dyn Fn(usize) -> u64| matrix(std::array::from_fn(|k| coords(aes, f(7 - k))));
        let mut pairs = [0; 4];
        for u in 0..2 {
            let (mut sums, mut back, mut m) = ([0; 8], [0; 8], 0);
            for i in 0..4 {
                for j in i + 1..4 {
                    sums[7 - 4 * u - i] |= 1 << m;
                    sums[7 - 4 * u - j] |= 1 << m;
                    back[m] = coords(&CROSS, kmul(PHI[i], PHI[j])) << (4 * u);
                    m += 1;
                }
            }
            (pairs[u], pairs[2 + u]) = (matrix(sums), matrix(back));
        }
        Tables {
            low: std::array::from_fn(|e| embed(&|k| kmul(PHI[k & 3], omega(2 * e as u64) ^ (k < 4) as u64))),
            high: embed(&|k| PHI[k & 3]),
            pairs,
            rotate: [16, 12, 8, 7, 31].map(|n| bytes(|i| ((i & 32) | (((i ^ 7) + n) & 31) ^ 7) as u8)),
            copy: std::array::from_fn(|r| bytes(|i| ((i & 32) | (24 + r) ^ 7) as u8)),
        }
    })
}

/// The bytes that hold the set bits of x.
fn byte_mask(x: u32) -> u64 {
    (0..64).fold(0, |m, i| m | ((x >> ((i ^ 7) & 31) & 1) as u64) << i)
}

/// From the four registers of a row that hold the blocks with delta = 2e, 2e + 1 to the planes of its four half-words.
/// order picks the place of a bit in its group of eight bytes.
#[inline(always)]
unsafe fn planes(s: *const V, order: V) -> [V; 4] {
    let join = _mm512_setr_epi32(0, 8, 1, 9, 2, 10, 3, 11, 4, 12, 5, 13, 6, 14, 7, 15);
    let (s0, s1, s2, s3) = (*s, *s.add(1), *s.add(2), *s.add(3));
    let (l, h) = (_mm512_unpacklo_epi8(s0, s1), _mm512_unpackhi_epi8(s0, s1));
    let (a, b) = (_mm512_unpacklo_epi8(s2, s3), _mm512_unpackhi_epi8(s2, s3));
    [_mm512_unpacklo_epi16(l, a), _mm512_unpackhi_epi16(l, a), _mm512_unpacklo_epi16(h, b), _mm512_unpackhi_epi16(h, b)]
        .map(|x| affine(order, _mm512_permutexvar_epi32(join, x)))
}
const FALLING: u64 = 0x0102040810204080;
const RISING: u64 = 0x8040201008040201;

/// Layer J of the transform on 16 registers at the points from x, backward and forward.
#[inline(always)]
fn backward<const J: usize>(tw: &Tower, a: &mut [V; 16], x: usize) {
    for p in (0..16).step_by(2 << J) {
        let t = tw.byte((x + p) >> J);
        for i in p..p + (1 << J) {
            a[i + (1 << J)] = xor(a[i + (1 << J)], a[i]);
            a[i] = xor(a[i], gmul(a[i + (1 << J)], t));
        }
    }
}
#[inline(always)]
fn forward<const J: usize>(tw: &Tower, a: &mut [V; 16], x: usize) {
    for p in (0..16).step_by(2 << J) {
        let t = tw.byte((x + p) >> J);
        for i in p..p + (1 << J) {
            a[i] = xor(a[i], gmul(a[i + (1 << J)], t));
            a[i + (1 << J)] = xor(a[i + (1 << J)], a[i]);
        }
    }
}

/// Group k of 16 points of a row: its planes go to on (stride ts), and the first four layers of interpolation to off.
#[inline(never)]
unsafe fn enter(s: *const V, k: usize, off: *mut V, on: *mut V, ts: usize) {
    let (tw, tb) = (tower(), tables());
    for e in 0..8 {
        let p = planes(s.add(32 * k + 4 * e), splat(FALLING));
        for c in 0..4 {
            *on.add(c * ts + e) = p[c];
        }
    }
    for c in 0..4 {
        let mut a: [V; 16] = std::array::from_fn(|i| {
            affine(*on.add(c * ts + i / 2), splat(if i & 1 == 0 { tb.low[8 * k + i / 2] } else { tb.high }))
        });
        backward::<1>(tw, &mut a, 16 * k);
        backward::<2>(tw, &mut a, 16 * k);
        backward::<3>(tw, &mut a, 16 * k);
        for i in 0..16 {
            *off.add(c * OFF + 17 * k + i) = a[i];
        }
    }
}
/// The upper four layers of n half-words: interpolation on the domain, then evaluation on the next 256 points.
#[inline(never)]
unsafe fn cross(off: *mut V, n: usize) {
    let tw = tower();
    for w in 0..n {
        for o in 0..16 {
            let e = off.add(w * OFF + o);
            let mut a: [V; 16] = std::array::from_fn(|i| *e.add(17 * i));
            backward::<0>(tw, &mut a, 0);
            backward::<1>(tw, &mut a, 0);
            backward::<2>(tw, &mut a, 0);
            backward::<3>(tw, &mut a, 0);
            forward::<3>(tw, &mut a, 16);
            forward::<2>(tw, &mut a, 16);
            forward::<1>(tw, &mut a, 16);
            forward::<0>(tw, &mut a, 16);
            for i in 0..16 {
                *e.add(17 * i) = a[i];
            }
        }
    }
}
/// Down to lines through pairs of points, in group k.
#[inline(never)]
unsafe fn leave(off: *const V, n: usize, k: usize, o: *mut V, os: usize) {
    let tw = tower();
    for w in 0..n {
        let mut a: [V; 16] = std::array::from_fn(|i| *off.add(w * OFF + 17 * k + i));
        forward::<3>(tw, &mut a, 256 + 16 * k);
        forward::<2>(tw, &mut a, 256 + 16 * k);
        forward::<1>(tw, &mut a, 256 + 16 * k);
        for i in 0..16 {
            *o.add(w * os + i) = a[i];
        }
    }
}

/// Adds the defects p[4 j + column] of one group of gates to the sums of one point. Each of the eight bits of a byte is summed
/// on its own, 64 gates to a word of K. Sums 0 to 5 are for the j, 6 and 7 for the checksums; key[2 sum + u_0] holds the
/// weights for g_6 = 0, 1.
#[inline(never)]
unsafe fn gather(p: *const V, acc: *mut V, key: &[V; 16], transpose: V) {
    let mut r = [[zero(); 4]; 8];
    for q in 0..4 {
        let w: [V; 6] = std::array::from_fn(|j| {
            let p = (p.add(4 * j + 2 * (q & 1)) as *const __m256i).add(q >> 1);
            permute(transpose, affine(splat(RISING), _mm512_inserti64x4::<1>(_mm512_castsi256_si512(*p), *p.add(2))))
        });
        let mut x = w[0];
        for j in 0..6 {
            r[j][q] = w[j];
            if j > 0 {
                x = _mm512_ternarylogic_epi64::<0x78>(xor(_mm512_add_epi64(x, x), w[j]), _mm512_srai_epi64::<63>(x), splat(0x1b));
            }
        }
        r[6][q] = xor(xor3(xor3(w[0], w[1], w[2]), w[3], w[4]), w[5]);
        r[7][q] = x;
    }
    for (b, r) in r.iter().enumerate() {
        let (k, l) = (key[2 * b], key[2 * b + 1]);
        macro_rules! half {
            ($o:literal) => {
                let a = acc.add(2 * b + $o);
                let s = xor3(*a, _mm512_clmulepi64_epi128::<$o>(r[0], k), _mm512_clmulepi64_epi128::<{ 16 + $o }>(r[1], k));
                *a = xor3(s, _mm512_clmulepi64_epi128::<$o>(r[2], l), _mm512_clmulepi64_epi128::<{ 16 + $o }>(r[3], l));
            };
        }
        half!(0);
        half!(1);
    }
}

/// G on one column, given how to add and how to rotate.
macro_rules! quarter {
    ($add:ident, $rot:ident, $a:ident, $b:ident, $c:ident, $d:ident, $x:ident, $y:ident) => {
        $add!(0, $a, $b);
        $add!(1, $a, $x);
        $rot!($d, $a, 0);
        $add!(2, $c, $d);
        $rot!($b, $c, 1);
        $add!(3, $a, $b);
        $add!(4, $a, $y);
        $rot!($d, $a, 2);
        $add!(5, $c, $d);
        $rot!($b, $c, 3);
    };
}

/// m[j][x] = the sum over gates and blocks of the weight to the power 2^j times chi at the point x < 512. The weight leaves
/// out theta_3 to theta_12. The linear gates add nothing, since the table was filled to meet them.
pub fn skip(tiles: &Tiles, w: &Weights) -> Vec<Vec<F>> {
    let (tw, tb) = (tower(), tables());
    let mut acc = vec![zero(); 384 * 16];
    // the state and message words (16 + 16) off and on the domain; the carries off the domain; a group of them; defects
    let (mut off, mut on, mut carries) = (vec![zero(); 32 * OFF], vec![zero(); 32 * ON], vec![zero(); 24 * OFF]);
    let (mut group, mut defects) = ([zero(); 24 * 17], [zero(); 48]);
    let (acc, off, on, carries) = (acc.as_mut_ptr(), off.as_mut_ptr(), on.as_mut_ptr(), carries.as_mut_ptr());
    let (t, p) = (group.as_mut_ptr(), defects.as_mut_ptr());
    let (iv, low): ([u64; 4], u64) = (std::array::from_fn(|i| byte_mask(IV[i])), byte_mask(255));
    let pm = tb.pairs.map(splat);
    let transpose = tw.transpose[0];
    let row = |t: usize, r: usize| tiles.row(t, r) as *const V;
    unsafe {
        // on the domain c = a b bit by bit, and chi is the sum of phi_i phi_j (a_i + a_j)(b_i + b_j)
        let and = |a: V, b: V| {
            let f = |u: usize| affine(_mm512_and_si512(affine(a, pm[u]), affine(b, pm[u])), pm[2 + u]);
            xor(f(0), f(1))
        };
        // the product of two lines modulo X^2 + X + cc, plus a third
        let lines = |i: usize, a: [V; 2], b: [V; 2], c: [V; 2], cc: V| {
            let z = gmul(a[0], b[0]);
            *p.add(i) = xor3(z, gmul(gmul(a[1], b[1]), cc), c[0]);
            *p.add(24 + i) = xor3(z, gmul(xor(a[0], a[1]), xor(b[0], b[1])), c[1]);
        };
        let shift = |o: V| _mm512_maskz_permutexvar_epi8(!0x8000000080, tb.rotate[4], o);
        // the rest of the first state; returns the half-word of control bits
        let start = |s: *mut V, st: usize| {
            let q = *s.add(15 * st);
            for c in 0..4 {
                *s.add((8 + c) * st) = _mm512_maskz_permutexvar_epi8(iv[c], tb.copy[0], q);
            }
            *s.add(14 * st) = _mm512_maskz_mov_epi8(low, *s.add(14 * st));
            *s.add(15 * st) = _mm512_maskz_mov_epi8(low, q);
            q
        };
        let piece = |j: usize, c: usize| if j < 2 { 4 * j + c } else { 4 * j + 8 + c };
        for tile in 0..tiles.used {
            let keys = |g: usize| -> [V; 16] {
                std::array::from_fn(|i| {
                    let [a, b] = w.key(i / 2, tile, i & 1, g);
                    _mm512_set4_epi64(b as i64, a as i64, b as i64, a as i64)
                })
            };
            // inputs, and the gates that select
            let key = keys(14);
            for k in 0..16 {
                for (r, o) in [(R_M, 16), (R_M + 1, 20), (R_M + 2, 24), (R_M + 3, 28), (R_CV, 0), (R_CV + 1, 4), (R_IO, 12)] {
                    enter(row(tile, r), k, off.add(o * OFF), on.add(o * ON + 8 * k), ON);
                }
                for j in 0..2 {
                    enter(row(tile, R_CUR + j), k, carries.add(4 * j * OFF), t.add(32 * j), 8);
                }
                for e in 0..8 {
                    let u = on.add(8 * k + e);
                    let q = start(u, ON);
                    for j in 0..6 {
                        let a = permute(tb.copy[1 + j], q);
                        for c in 0..4 {
                            *p.add(4 * j + c) = and(a, xor(*t.add(32 * (j & 1) + 8 * c + e), *u.add(piece(j, c) * ON)));
                        }
                    }
                    gather(p, acc.add(16 * (8 * k + e)), &key, transpose);
                }
            }
            cross(off, 8);
            cross(off.add(12 * OFF), 20);
            cross(carries, 8);
            for k in 0..16 {
                leave(off, 8, k, off.add(17 * k), OFF);
                leave(off.add(12 * OFF), 20, k, off.add(12 * OFF + 17 * k), OFF);
                leave(carries, 8, k, t, 17);
                for e in (0..16).step_by(2) {
                    let u = off.add(17 * k + e);
                    let (q, cc) = ([start(u, OFF), start(u.add(1), OFF)], tw.byte(128 + 8 * k + e / 2));
                    for i in 0..24 {
                        prefetch(row(tile, 0).add(192 * k + 12 * e + i));
                    }
                    for j in 0..6 {
                        let a = q.map(|q| permute(tb.copy[1 + j], q));
                        for c in 0..4 {
                            let b = [0, 1].map(|i| xor(*t.add((4 * (j & 1) + c) * 17 + e + i), *u.add(piece(j, c) * OFF + i)));
                            lines(4 * j + c, a, b, [zero(); 2], cc);
                        }
                    }
                    gather(p, acc.add(16 * (128 + 16 * k + e)), &key, transpose);
                    gather(p.add(24), acc.add(16 * (129 + 16 * k + e)), &key, transpose);
                }
            }
            // the half-rounds
            for h in 0..14 {
                let (key, dg) = (keys(h), h & 1);
                let place = |c: usize| [c, 4 + ((c + dg) & 3), 8 + ((c + 2 * dg) & 3), 12 + ((c + 3 * dg) & 3)];
                for k in 0..16 {
                    for j in 0..6 {
                        enter(row(tile, carry_row(h, j)), k, carries.add(4 * j * OFF), t.add(32 * j), 8);
                    }
                    for e in 0..8 {
                        for col in 0..4 {
                            let u = on.add(8 * k + e);
                            let s = place(col).map(|i| u.add(i * ON));
                            let (mut a, mut b, mut c, mut d) = (*s[0], *s[1], *s[2], *s[3]);
                            let [x, y] = [0, 1].map(|i| *u.add((16 + message_word(h, col, i)) * ON));
                            macro_rules! add {
                                ($j:literal, $x:ident, $y:ident) => {
                                    let cin = shift(*t.add(32 * $j + 8 * col + e));
                                    let l = xor($x, cin);
                                    *p.add(4 * $j + col) = and(l, xor($y, cin));
                                    $x = xor(l, $y);
                                };
                            }
                            macro_rules! rot {
                                ($x:ident, $y:ident, $r:literal) => {
                                    $x = permute(tb.rotate[$r], xor($x, $y));
                                };
                            }
                            quarter!(add, rot, a, b, c, d, x, y);
                            (*s[0], *s[1], *s[2], *s[3]) = (a, b, c, d);
                        }
                        gather(p, acc.add(16 * (8 * k + e)), &key, transpose);
                    }
                }
                cross(carries, 24);
                let mut next = if h < 13 { row(tile, 6 * h + 6) } else { row(tile + 1, R_IO) };
                for k in 0..16 {
                    leave(carries, 24, k, t, 17);
                    for e in (0..16).step_by(2) {
                        let cc = tw.byte(128 + 8 * k + e / 2);
                        for col in 0..4 {
                            let u = off.add(17 * k + e);
                            let two = |p: *const V| [*p, *p.add(1)];
                            let s = place(col).map(|i| u.add(i * OFF));
                            let (mut a, mut b, mut c, mut d) = (two(s[0]), two(s[1]), two(s[2]), two(s[3]));
                            let [x, y] = [0, 1].map(|i| two(u.add((16 + message_word(h, col, i)) * OFF)));
                            let sum = |a: [V; 2], b: [V; 2]| [xor(a[0], b[0]), xor(a[1], b[1])];
                            macro_rules! add {
                                ($j:literal, $x:ident, $y:ident) => {
                                    let o = two(t.add((4 * $j + col) * 17 + e));
                                    let cin = o.map(shift);
                                    let l = sum($x, cin);
                                    lines(4 * $j + col, l, sum($y, cin), sum(o, cin), cc);
                                    $x = sum(l, $y);
                                };
                            }
                            macro_rules! rot {
                                ($x:ident, $y:ident, $r:literal) => {
                                    $x = sum($x, $y).map(|v| permute(tb.rotate[$r], v));
                                };
                            }
                            for _ in 0..6 {
                                prefetch(next);
                                next = next.wrapping_add(1);
                            }
                            quarter!(add, rot, a, b, c, d, x, y);
                            for (s, v) in s.iter().zip([a, b, c, d]) {
                                (**s, *s.add(1)) = (v[0], v[1]);
                            }
                        }
                        gather(p, acc.add(16 * (128 + 16 * k + e)), &key, transpose);
                        gather(p.add(24), acc.add(16 * (129 + 16 * k + e)), &key, transpose);
                    }
                }
            }
        }
        // bit i of point x is quarter i / 2 of register i mod 2; squaring a sum of bits squares its weights
        let quarter = |x: usize, b: usize, i: usize| *(acc.add(16 * x + 2 * b + (i & 1)) as *const crate::simd::X).add(i >> 1);
        let mut sums: Vec<F> =
            (0..3072).map(|n| (0..8).fold(F::ZERO, |s, b| s + w.u[b].mulk(kred(quarter(n >> 3, b, n & 7))))).collect();
        let mut m = vec![];
        for _ in 0..8 {
            let join = |s: &[F], basis: &[u64]| s.iter().zip(basis).fold(F::ZERO, |a, (x, k)| a + x.mulk(*k));
            let mut v: Vec<F> = sums[..1024].chunks(4).map(|s| join(s, &CROSS)).collect();
            for (i, s) in sums[1024..].chunks(16).enumerate() {
                let (lo, hi) = (join(&s[..8], &tw.aes), join(&s[8..], &tw.aes));
                let y = lo + hi.mulk(omega(256 + 2 * i as u64));
                v.extend([y, y + hi]);
            }
            m.push(v);
            sums.iter_mut().for_each(|x| *x = x.sq());
        }
        m
    }
}

/// Sums over the 1,024 blocks of a tile that share u_0, with weights co[u / 2], for every bit of a row.
pub struct Folder {
    /// for each pair of points, the matrices from planes to the 24 bytes of a sum
    matrices: Vec<[u64; 24]>,
    planes: Vec<V>,
}
impl Folder {
    pub fn new(co: &[F]) -> Folder {
        let matrices = co
            .chunks(8)
            .map(|c| {
                std::array::from_fn(|j| {
                    let byte = |k: usize| (c[(k & 3) * 2 + k / 4].0[j / 8] >> (8 * (j & 7))) as u8;
                    matrix(std::array::from_fn(|k| byte(7 - k)))
                })
            })
            .collect();
        Folder { matrices, planes: vec![zero(); 4 * ON] }
    }
    /// o[16 u_0 + 4 column + i] gets the sums for bits 8 i.. of that half-word; next is the row to prefetch.
    #[inline(never)]
    pub fn fold(&mut self, row: &[crate::simd::V], next: *const crate::simd::V, o: &mut [F8]) {
        assert!(row.len() == 512 && o.len() == 32);
        let (row, mut next, t) = (row.as_ptr() as *const V, next as *const V, self.planes.as_mut_ptr());
        let transpose = tower().transpose[0];
        unsafe {
            for e in 0..128 {
                let p = planes(row.add(4 * e), splat(RISING));
                for c in 0..4 {
                    *t.add(c * ON + e) = p[c];
                }
            }
            for c in 0..4 {
                let mut a = [zero(); 24];
                for (e, m) in self.matrices.chunks_exact(2).enumerate() {
                    let (x, y) = (*t.add(c * ON + 2 * e), *t.add(c * ON + 2 * e + 1));
                    prefetch(next);
                    prefetch(next.wrapping_add(1));
                    next = next.wrapping_add(2);
                    for j in 0..24 {
                        a[j] = xor3(a[j], affine(x, splat(m[0][j])), affine(y, splat(m[1][j])));
                    }
                }
                for l in 0..3 {
                    let mut w: [crate::simd::V; 8] = std::array::from_fn(|i| crate::simd::V(a[8 * l + i]));
                    crate::wide::table::transpose8(&mut w);
                    for (i, w) in w.iter().enumerate() {
                        o[16 * (i >> 2) + 4 * c + (i & 3)].0[l] = crate::simd::V(permute(transpose, w.0));
                    }
                }
            }
        }
    }
}
