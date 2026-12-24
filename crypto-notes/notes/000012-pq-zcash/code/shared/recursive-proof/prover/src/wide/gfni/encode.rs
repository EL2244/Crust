//! The commitment at level 0, from rows: first the layers above the strata, row by row, then each stratum with its leaves.
use super::tower::*;
use crate::hash::{sides, Trees};
use crate::hash::{compress16, Dg};
use crate::simd;
use crate::wide::table::{prefetch, Buf, Tiles};
use std::arch::x86_64::*;

/// The codeword, by stratum and row. Sixteen positions are stored as their low halves and then their high halves.
pub struct Code {
    rows: usize,
    /// height and number of the strata
    d: usize,
    t: usize,
    code: Buf<V>,
}

impl Code {
    /// The shapes that these kernels serve.
    pub fn serves(d: usize, t: usize) -> bool {
        t <= 256 && (6..=13).contains(&d) && t << d <= 1 << 20
    }
    pub fn new(rows: usize, d: usize, t: usize) -> Code {
        assert!(Code::serves(d, t));
        Code { rows, d, t, code: Buf::new((t.next_multiple_of(8) * rows) << (d - 3)) }
    }
    /// Encodes the table, and returns the digests of the columns.
    pub fn encode(&mut self, tiles: &Tiles, trees: &Trees) -> Vec<Dg> {
        (0..self.rows).for_each(|r| self.top(tiles, r));
        let mut leaves = vec![[0; 4]; self.t << self.d];
        leaves.chunks_mut(1 << self.d).enumerate().for_each(|(s, o)| self.low(s, trees, o));
        leaves
    }

    /// The layers of row r above the strata. Cut the row into pieces of 2^d words; each stratum gets one combination of them.
    /// There are at most 256 strata, so these twiddles are bytes.
    #[inline(never)]
    fn top(&self, tiles: &Tiles, r: usize) {
        let tw = tower();
        let (d, n) = (self.d, 1 << (self.d - 3));
        let nz = (tiles.used * 4096).div_ceil(1 << d).max(1);
        let m = nz.next_power_of_two().ilog2() as usize;
        let lim = self.t.next_multiple_of(8);
        let mut src = vec![[zero(); 8]; nz];
        let mut b = vec![[zero(); 2]; 1 << m];
        let stride = self.rows * n;
        unsafe {
            for c in (0..n).step_by(8) {
                for (h, s) in src.iter_mut().enumerate() {
                    let p = h * n + c;
                    let x = (tiles.row(p >> 9, r) as *const V).wrapping_add(p & 511);
                    let live = p < tiles.used * 512;
                    for i in 0..8 {
                        prefetch(x.wrapping_add(8 + i));
                        s[i] = if live { tw.enter(*x.add(i)) } else { zero() };
                    }
                }
                for i in (0..8).step_by(2) {
                    for x0 in (0..self.t).step_by(1 << m) {
                        for (o, s) in b.iter_mut().zip(&src) {
                            *o = [s[i], s[i + 1]];
                        }
                        b[nz..].fill([zero(); 2]);
                        top(tw, &mut b, m, x0, lim, self.code.at(r * n + c + i), stride);
                    }
                }
            }
            _mm_sfence();
        }
    }

    /// The layers inside stratum s, the way back to the usual basis, and the digests of the leaves.
    fn low(&self, s: usize, trees: &Trees, out: &mut [[u64; 4]]) {
        let tw = tower();
        let (d, rows) = (self.d, self.rows);
        let (n, groups) = (1usize << (d - 3), 1usize << (d - 4));
        let x0 = (s as u64) << d;
        // twiddles of the layers between registers, as a heap: layer j starts at 2^(d - 1 - j)
        let mut heap = vec![Twiddle::default(); n];
        for j in 3..d {
            for i in 0..1 << (d - 1 - j) {
                heap[(1 << (d - 1 - j)) + i] = tw.at((x0 >> j) + 2 * i as u64);
            }
        }
        // twiddles of the last three layers, which act inside a pair of registers
        const PLACE: [[u64; 8]; 3] = [[0, 0, 0, 0, 2, 2, 2, 2], [0, 0, 4, 4, 2, 2, 6, 6], [0, 2, 8, 10, 4, 6, 12, 14]];
        let inner: Vec<[[V; 4]; 3]> = (0..groups as u64)
            .map(|g| {
                std::array::from_fn(|l| {
                    let t: [Twiddle; 8] = std::array::from_fn(|i| tw.at(((x0 + 16 * g) >> (2 - l)) + PLACE[l][i]));
                    std::array::from_fn(|r| unsafe { std::mem::transmute::<[u64; 8], V>(t.map(|x| x.0[r])) })
                })
            })
            .collect();
        let mut b = vec![zero(); n];
        let mut msg = vec![zero(); 17 * groups];
        let mut state = vec![[zero(); 8]; groups];
        let words = rows + trees.index(); // the column, and the index of a keyed leaf
        unsafe {
            let lane = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
            state.fill(sides(&trees.node(0, 0, None)).map(|k| k.0));
            for r in 0..words {
                let m = msg.as_mut_ptr().add(2 * (r & 7));
                if r < rows {
                    let x = self.code.at((s * rows + r) * n);
                    let y = between(x, b.as_mut_ptr(), d, &heap, &tw.swap);
                    let last = match x0 >> 16 {
                        0 => inside::<2, 2, 2, 2>,
                        1 => inside::<2, 2, 2, 4>,
                        2..4 => inside::<2, 2, 4, 4>,
                        4..8 => inside::<2, 4, 4, 4>,
                        _ => inside::<4, 4, 4, 4>,
                    };
                    last(tw, x, y, m, &heap[groups..], &inner);
                } else {
                    for g in 0..groups {
                        *m.add(17 * g) = _mm512_add_epi32(_mm512_set1_epi32((x0 as usize + 16 * g) as i32), lane);
                        for i in 1..16 - 2 * (r & 7) {
                            *m.add(17 * g + i) = zero();
                        }
                    }
                }
                if r & 7 == 7 || r + 1 == words {
                    for m in msg.chunks_exact_mut(17) {
                        m[2 * (r & 7) + 2..16].fill(zero());
                    }
                    let lf = trees.leaf_lf(r / 8, rows);
                    for (st, m) in state.iter_mut().zip(msg.chunks_exact(17)) {
                        let (k, nil) = (st.map(simd::V), simd::V::zero());
                        let o = compress16(&k, &std::array::from_fn(|i| simd::V(m[i])), nil, nil, lf);
                        *st = std::array::from_fn(|i| o[i].0);
                    }
                }
            }
            let ix = _mm512_slli_epi32::<3>(lane);
            for (st, o) in state.iter().zip(out.chunks_exact_mut(16)) {
                for i in 0..8 {
                    _mm512_i32scatter_epi32::<4>((o.as_mut_ptr() as *mut i32).add(i) as _, ix, st[i]);
                }
            }
        }
    }

    /// Column x of the codeword.
    pub fn column(&self, x: usize) -> Vec<u64> {
        let d = self.d;
        let get = |r: usize| unsafe {
            let p =
                (self.code.at(0) as *const u32).add(2 * ((((x >> d) * self.rows + r) << d) + (x & ((1 << d) - 16))) + (x & 15));
            *p as u64 | (*p.add(16) as u64) << 32
        };
        (0..self.rows).map(get).collect()
    }
}

/// Evaluates b, 2^m coefficients of two registers each, at the strata x0.. below lim.
unsafe fn top(tw: &Tower, b: &mut [[V; 2]], m: usize, x0: usize, lim: usize, out: *mut V, stride: usize) {
    let put = |x: usize, i: usize, v: V| _mm512_stream_si512(out.add(x * stride + i), v);
    if m >= 3 && x0 + (7 << (m - 3)) < lim {
        let t: [[V; 4]; 7] = std::array::from_fn(|k| {
            let l = (k + 1).ilog2() as usize;
            [tw.byte((x0 >> (m - 1 - l)) + 2 * (k + 1 - (1 << l))); 4]
        });
        let q = 1 << (m - 3);
        for j in 0..q {
            for i in 0..2 {
                let mut a: [V; 8] = std::array::from_fn(|k| b.get_unchecked(j + k * q)[i]);
                radix8::<1>(&mut a, &t, &tw.swap);
                for k in 0..8 {
                    if m == 3 {
                        put(x0 + k, i, a[k]);
                    } else {
                        b.get_unchecked_mut(j + k * q)[i] = a[k];
                    }
                }
            }
        }
        if m > 3 {
            for (k, c) in b.chunks_exact_mut(q).enumerate() {
                top(tw, c, m - 3, x0 + k * q, lim, out, stride);
            }
        }
    } else if m == 0 {
        put(x0, 0, b[0][0]);
        put(x0, 1, b[0][1]);
    } else {
        let (l, h) = b.split_at_mut(1 << (m - 1));
        let t = [tw.byte(x0 >> (m - 1)); 4];
        for (l, h) in l.iter_mut().zip(h.iter_mut()) {
            butterfly::<1>(&mut l[0], &mut h[0], &t, &tw.swap);
            butterfly::<1>(&mut l[1], &mut h[1], &t, &tw.swap);
        }
        top(tw, l, m - 1, x0, lim, out, stride);
        if x0 + h.len() < lim {
            top(tw, h, m - 1, x0 + h.len(), lim, out, stride);
        }
    }
}

/// Layers d - 1 down to 4, from x into b. With at most 2^20 points their twiddles lie in GF(2^16). Returns where the result is.
#[inline(never)]
unsafe fn between(x: *mut V, b: *mut V, d: usize, heap: &[Twiddle], swap: &[V; 3]) -> *const V {
    let n = 1 << (d - 3);
    let (mut y, mut j) = (x as *const V, d - 1);
    while j % 3 != 0 {
        let (q, k) = (1 << (j - 3), 1 << (d - 1 - j));
        for u in 0..k {
            let t = spread(heap[k + u]);
            for i in 2 * q * u..2 * q * u + q {
                let (mut l, mut h) = (*y.add(i), *y.add(i + q));
                butterfly::<2>(&mut l, &mut h, &t, swap);
                (*b.add(i), *b.add(i + q)) = (l, h);
            }
        }
        (y, j) = (b, j - 1);
    }
    while j > 3 {
        let (q, k) = (1 << (j - 5), 1 << (d - 1 - j));
        for (u, o) in (0..n).step_by(8 * q).enumerate() {
            let t: [[V; 4]; 7] = std::array::from_fn(|i| {
                let l = (i + 1).ilog2() as usize;
                spread(heap[((k + u) << l) + i + 1 - (1 << l)])
            });
            for i in o..o + q {
                let mut a: [V; 8] = std::array::from_fn(|k| *y.add(i + k * q));
                radix8::<2>(&mut a, &t, swap);
                for k in 0..8 {
                    *b.add(i + k * q) = a[k];
                }
            }
        }
        (y, j) = (b, j - 3);
    }
    y
}

/// The last four layers on 16 positions at a time; A to D are the widths of the twiddles of layers 3 to 0. The values go
/// to x and to the message registers m, as 16 low halves and 16 high halves.
unsafe fn inside<const A: usize, const B: usize, const C: usize, const D: usize>(
    tw: &Tower,
    x: *mut V,
    y: *const V,
    m: *mut V,
    heap: &[Twiddle],
    inner: &[[[V; 4]; 3]],
) {
    // the butterflies leave the positions in the order 0 1 4 5 2 3 6 7 of pairs; halves undoes it while it gathers bytes to halves
    const ORDER: [usize; 8] = [0, 1, 4, 5, 2, 3, 6, 7];
    let halves = bytes(|i| ((i >> 2 & 1) * 32 + (i & 3) * 8 + ORDER[i >> 3]) as u8);
    let swap = tw.swap;
    let n = 2 * inner.len();
    for (g, t) in inner.iter().enumerate() {
        prefetch(x.wrapping_add(2 * n + 2 * g));
        prefetch(x.wrapping_add(2 * n + 2 * g + 1));
        let (mut a, mut e) = (*y.add(2 * g), *y.add(2 * g + 1));
        butterfly::<A>(&mut a, &mut e, &spread(*heap.get_unchecked(g)), &swap);
        let (mut l, mut h) = (_mm512_shuffle_i64x2::<0x44>(a, e), _mm512_shuffle_i64x2::<0xee>(a, e));
        butterfly::<B>(&mut l, &mut h, &t[0], &swap);
        let (mut a, mut e) = (_mm512_shuffle_i64x2::<0x88>(l, h), _mm512_shuffle_i64x2::<0xdd>(l, h));
        butterfly::<C>(&mut a, &mut e, &t[1], &swap);
        let (mut l, mut h) = (_mm512_unpacklo_epi64(a, e), _mm512_unpackhi_epi64(a, e));
        butterfly::<D>(&mut l, &mut h, &t[2], &swap);
        let (a, e) = (tw.leave_transposed(l), tw.leave_transposed(h));
        let (lo, hi) = (permute(halves, _mm512_shuffle_i64x2::<0x44>(a, e)), permute(halves, _mm512_shuffle_i64x2::<0xee>(a, e)));
        (*x.add(2 * g), *x.add(2 * g + 1)) = (lo, hi);
        (*m.add(17 * g), *m.add(17 * g + 1)) = (lo, hi);
    }
}
