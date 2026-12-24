//! The kernels of the ring check's prover, over either prime M: sums of products in eight 64-bit lanes,
//! reduced once at their end. A product must stay below 2^52, since mac keeps 52 bits of it, and a sum below
//! 2^64. The bounds on factors and on counts of terms stand at each kernel or at its callers. M is below
//! 2^23.

use crate::boolean::arr::from_fn;
use crate::boolean::arr::map;
use crate::boolean::simd::Buf;
use crate::lattice::fq::*;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// DF integers. As factors that all lanes share they must be below 2^23, as the coordinates of an element
/// are.
pub type Weight = [u64; DF];
/// Sixteen values, the two vectors that weigh takes at a time.
pub type Line = [[u32; 8]; 2];
/// The sums of weigh: entry [t][b] is coordinate t of the values in vector b.
pub type Sums = [[V; 2]; DF];

/// Eight values as the lanes of a vector.
#[inline(always)]
pub fn lanes(x: &[u32; 8]) -> V {
    // SAFETY: x holds the eight u32 that load32 reads.
    unsafe { load32(x.as_ptr()) }
}
/// The low 32 bits of each lane.
#[inline(always)]
fn narrow(x: V) -> [u32; 8] {
    let mut out = [0; 8];
    // SAFETY: out holds the eight u32 that store32 writes.
    unsafe { store32(out.as_mut_ptr(), x) }
    out
}
/// Entries 8 b to 8 b + 7 of a polynomial.
#[inline(always)]
pub fn piece(x: &[u32; 256], b: usize) -> V {
    lanes(&x.as_chunks().0[b])
}
/// The lanes of a vector.
#[inline(always)]
fn words(x: V) -> [u64; 8] {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// The bytes of a line as one vector.
#[inline(always)]
pub fn whole(x: &Line) -> V {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(*x) }
}
/// The line of a vector's bytes.
#[inline(always)]
pub fn line(x: V) -> Line {
    // SAFETY: both types have 64 bytes, and every bit pattern is valid for both.
    unsafe { core::mem::transmute(x) }
}
/// An element's coordinates as a weight.
pub fn weight<const M: u32>(x: G<M>) -> Weight {
    map(x.0, u64::from)
}
/// x as a factor of add_mat, in half M's field.
pub(crate) fn mat<const M: u32>(x: G<M>) -> Mat {
    Mat(from_fn(|i| if i >= DF - 1 { x.0[i + 1 - DF] } else { mulm(x.0[i + 1], NU, M) } as u64))
}
/// Any lanes, reduced modulo M.
#[inline(always)]
pub fn canon<const M: u32>(a: F8) -> F8 {
    F8(map(a.0, |x| csubm::<M>(red64m::<M>(x))))
}
/// a - b + M, for b at most M.
#[inline(always)]
pub(crate) fn less<const M: u32>(a: F8, b: F8) -> F8 {
    F8(from_fn(|t| vsub(vadd(a.0[t], sp(M as u64)), b.0[t])))
}
/// a m mod M, for a below 2^25: the DF products below 2^48 sum below 2^52.
#[inline(always)]
pub fn times<const M: u32>(a: F8, m: &Mat) -> F8 {
    let mut s = F8::zero();
    s.add_mat(a, m);
    F8(map(s.0, |x| csubm::<M>(red52m::<M>(x))))
}
/// The sum of any lanes, modulo M.
pub fn total<const M: u32>(a: F8) -> G<M> {
    G::from_ints(&map(a.0, |x| _mm512_reduce_add_epi64(red64m::<M>(x)) as u64))
}
/// The eight elements as weights.
#[inline(always)]
pub fn weights(a: F8) -> [Weight; 8] {
    let w = map(a.0, words);
    from_fn(|l| from_fn(|t| w[t][l]))
}
/// The elements in their stored form.
pub(crate) fn stored(a: F8) -> F8s {
    let mut s = F8s::default();
    a.store(&mut s);
    s
}
/// The elements x(0) to x(7), one a lane.
pub(crate) fn gathered<const M: u32>(x: impl Fn(usize) -> G<M>) -> F8s {
    let x: [G<M>; 8] = from_fn(x);
    F8s(from_fn(|t| from_fn(|l| x[l].0[t])))
}
/// eq(p, x) for x below 2^|p|, coordinate k on bit k, eight values of x a group. p has three coordinates or
/// more.
pub fn eq_lanes<const M: u32>(p: &[G<M>]) -> Vec<F8s> {
    let one = |k: usize, l: usize| if l >> k & 1 == 1 { p[k] } else { G::ONE - p[k] };
    let mut t = vec![gathered(|l| one(0, l) * one(1, l) * one(2, l))];
    for x in &p[3..] {
        let m = mat(*x);
        for i in 0..t.len() {
            let a = F8::load(&t[i]);
            let high = times::<M>(a, &m);
            t[i] = stored(F8(map(less::<M>(a, high).0, csubm::<M>)));
            t.push(stored(high))
        }
    }
    t
}
/// The elements of groups of eight, in order.
pub fn elements(t: &[F8s]) -> Vec<F> {
    t.iter().flat_map(|x| from_fn::<F, 8, _>(|l| G(map(x.0, |c| c[l])))).collect()
}

/// s[t][b] += w[t] x[b], for x below 2^29. The caller bounds the count of terms.
#[inline(always)]
pub fn weigh(s: &mut Sums, x: &Line, w: &Weight) {
    let x = [lanes(&x[0]), lanes(&x[1])];
    for t in 0..DF {
        let w = sp(w[t]);
        s[t] = [mac(s[t][0], x[0], w), mac(s[t][1], x[1], w)]
    }
}
/// weigh over all terms, with the sums in registers.
#[inline(always)]
pub(crate) fn weigh_all<'a>(s: &mut Sums, terms: impl Iterator<Item = (&'a Line, &'a Weight)>) {
    let mut sums = *s;
    for (x, w) in terms {
        weigh(&mut sums, x, w)
    }
    *s = sums
}
/// The two vectors of elements in s.
#[inline(always)]
pub fn halves(s: &Sums) -> [F8; 2] {
    from_fn(|b| F8(from_fn(|t| s[t][b])))
}

/// The sixteen elements of s as integers.
pub(crate) fn integers(s: &Sums) -> [Weight; 16] {
    let [a, b] = map(halves(s), weights);
    from_fn(|l| if l < 8 { a[l] } else { b[l - 8] })
}

/// The table of dots for the elements p[0] to p[255].
pub fn table<const M: u32>(p: &[G<M>]) -> [F8; 32] {
    from_fn(|b| F8::load(&gathered(|l| p[8 * b + l])))
}
/// Lane i is sum_u rows[i][u] p[u] mod M, for the table of p. With values below 2^29 each product is below
/// 2^52, and the sum below 2^60.
#[inline(always)]
pub(crate) fn dots<const M: u32>(rows: [&[u32; 256]; 8], table: &[F8; 32]) -> F8 {
    // Two rows share each load of the table. Their sums over the lanes are taken in three steps, each of
    // which halves the count of vectors, so that row i ends in lane i.
    let pairs: [F8; 4] = from_fn(|i| {
        let (mut a, mut b) = (F8::zero(), F8::zero());
        let (x, y) = (rows[2 * i].as_chunks().0, rows[2 * i + 1].as_chunks().0);
        for (u, p) in table.iter().enumerate() {
            let (x, y) = (lanes(&x[u]), lanes(&y[u]));
            for t in 0..DF {
                a.0[t] = mac(a.0[t], x, p.0[t]);
                b.0[t] = mac(b.0[t], y, p.0[t])
            }
        }
        F8(from_fn(|t| vadd(_mm512_unpacklo_epi64(a.0[t], b.0[t]), _mm512_unpackhi_epi64(a.0[t], b.0[t]))))
    });
    let join = |a: V, b: V| vadd(_mm512_shuffle_i64x2::<0x88>(a, b), _mm512_shuffle_i64x2::<0xdd>(a, b));
    F8(from_fn(|t| {
        csubm::<M>(red64m::<M>(join(join(pairs[0].0[t], pairs[1].0[t]), join(pairs[2].0[t], pairs[3].0[t]))))
    }))
}

/// A table of C columns for rounds that bind the top bit of the row's number, eight rows a group, with values
/// below M.
pub struct Table<const M: u32, const C: usize> {
    groups: Buf<[F8s; C]>,
    rows: usize,
}
impl<const M: u32, const C: usize> Table<M, C> {
    /// A table of n groups, n at least 2, whose contents the caller sets.
    pub fn new(n: usize) -> Self {
        assert!(n >= 2);
        Self { groups: Buf::pooled(n), rows: 8 * n }
    }
    /// The groups in use, to write.
    pub(crate) fn groups_mut(&mut self) -> &mut [[F8s; C]] {
        &mut self.groups[..self.rows.div_ceil(8)]
    }
    /// The groups in use.
    pub fn groups(&self) -> &[[F8s; C]] {
        &self.groups[..self.rows.div_ceil(8)]
    }
    /// Column c of row 0.
    pub fn first(&self, c: usize) -> G<M> {
        G(map(self.groups[0][c].0, |x| x[0]))
    }
    /// The rows whose top bit is 0 and those whose top bit is 1. Once one group holds all rows, the upper
    /// ones move to a group of their own, and zeros fill both groups.
    fn split(&mut self) -> (&mut [[F8s; C]], &mut [[F8s; C]]) {
        let h = self.rows / 2;
        assert!(h.is_multiple_of(8) || matches!(h, 1 | 2 | 4));
        let (low, high) = self.groups.split_at_mut(h.div_ceil(8));
        if h < 8 {
            for (a, b) in low[0].iter_mut().zip(&mut high[0]) {
                for (a, b) in a.0.iter_mut().zip(&mut b.0) {
                    *b = from_fn(|l| if l < h { a[h + l] } else { 0 });
                    a[h..].fill(0)
                }
            }
        }
        let n = low.len();
        (low, &mut high[..n])
    }
    /// The sums that f adds up over the pairs of groups. A sum is reduced after 32 calls of f at most, so a
    /// call must add less than 2^59, and zero modulo M on zero rows. fold must follow before the next round.
    pub fn round<const N: usize>(
        &mut self,
        f: impl Fn(&mut [F8; N], &[F8s; C], &[F8s; C]) + Sync,
    ) -> [G<M>; N] {
        let (low, high) = self.split();
        let part = |(low, high): (&[[F8s; C]], &[[F8s; C]])| {
            let mut s = [F8::zero(); N];
            low.iter().zip(high).for_each(|(a, b)| f(&mut s, a, b));
            map(s, total::<M>)
        };
        let n = (64 / C).clamp(1, 32);
        let parts = low.par_chunks(n).zip(high.par_chunks(n)).map(part);
        parts.reduce(|| [G::ZERO; N], |a, b| from_fn(|i| a[i] + b[i]))
    }
    /// Binds the top bit to x, after round.
    pub fn fold(&mut self, x: G<M>) {
        let (m, h) = (mat(x), self.rows / 2);
        let (low, high) = self.groups.split_at_mut(h.div_ceil(8));
        low.par_iter_mut().zip(&high[..h.div_ceil(8)]).with_min_len((128 / C).max(1)).for_each(|(a, b)| {
            for (a, b) in a.iter_mut().zip(b) {
                // M + DF (2 M) M is below 2^52.
                let mut s = F8::load(a);
                s.add_mat(less::<M>(F8::load(b), s), &m);
                F8(map(s.0, |x| csubm::<M>(red52m::<M>(x)))).store(a)
            }
        });
        self.rows = h
    }
}
/// The terms of sum_i a_i b_i on the line from low to high, whose first n columns are the a_i and whose last
/// n the b_i: s0 takes the value at 0 and s2 the leading coefficient. A product is below NU (2 M)^2 < 2^51,
/// and a call adds less than n DF NU (2 M)^2, which is below 2^57 for n up to 11.
#[inline(always)]
pub fn products<const M: u32>(s0: &mut F8, s2: &mut F8, low: &[F8s], high: &[F8s]) {
    let n = low.len() / 2;
    for i in 0..n {
        let (a, b) = (F8::load(&low[i]), F8::load(&low[n + i]));
        s0.add_prod(a, b);
        s2.add_prod(less::<M>(F8::load(&high[i]), a), less::<M>(F8::load(&high[n + i]), b))
    }
}

/// y^0 to y^(N - 1) mod M.
pub(crate) fn base_powers<const M: u32, const N: usize>(y: u32) -> [u32; N] {
    let mut p = [1; N];
    for i in 1..N {
        p[i] = mulm(p[i - 1], y, M)
    }
    p
}
/// y^0 to y^(16 n - 1) mod M, sixteen a line.
pub(crate) fn power_lines<const M: u32>(y: u32, n: usize) -> Vec<Line> {
    let p = base_powers::<M, 17>(y);
    let (first, x): (Line, u32) = (from_fn(|b| from_fn(|l| p[8 * b + l])), p[16]);
    let times = |a: [u32; 8]| narrow(csubm::<M>(red52m::<M>(mac(vz(), lanes(&a), sp(x as u64)))));
    core::iter::successors(Some(first), |x| Some(map(*x, times))).take(n).collect()
}
/// Asks for a line that a later step reads. A prefetch reads nothing, so x may lie past its buffer.
#[inline(always)]
pub(crate) fn prefetch(x: *const Line) {
    _mm_prefetch::<_MM_HINT_T1>(x.cast())
}

/// The transpose of sixteen lines.
#[inline(always)]
pub(crate) fn transpose16(x: [&Line; 16]) -> [Line; 16] {
    let x = map(x, whole);
    let a: [V; 16] = from_fn(|i| {
        let (p, q) = (x[i & !1], x[i | 1]);
        if i & 1 == 0 { _mm512_unpacklo_epi32(p, q) } else { _mm512_unpackhi_epi32(p, q) }
    });
    // b[4 g + j] holds, in its 128-bit part p, entry 4 p + j of the lines 4 g to 4 g + 3.
    let b: [V; 16] = from_fn(|i| {
        let (p, q) = (a[(i & !3) + (i >> 1 & 1)], a[(i & !3) + 2 + (i >> 1 & 1)]);
        if i & 1 == 0 { _mm512_unpacklo_epi64(p, q) } else { _mm512_unpackhi_epi64(p, q) }
    });
    let c: [V; 16] = from_fn(|i| {
        let (p, q) = (b[(i & 8) + (i & 3)], b[(i & 8) + 4 + (i & 3)]);
        if i & 4 == 0 { _mm512_shuffle_i64x2::<0x88>(p, q) } else { _mm512_shuffle_i64x2::<0xdd>(p, q) }
    });
    from_fn(|i| {
        let (p, q) = (c[i & 7], c[8 + (i & 7)]);
        line(if i & 8 == 0 { _mm512_shuffle_i64x2::<0x88>(p, q) } else { _mm512_shuffle_i64x2::<0xdd>(p, q) })
    })
}
/// Word b has bit b of the 64 values, value i on bit i, for b below 24.
#[inline(always)]
pub fn planes(x: [&Line; 4]) -> [u64; 24] {
    let x = map(x, whole);
    let from = |k: usize, i: usize| (4 * (i % 32) + i / 32 + 2 * k) as u8;
    let index: [V; 2] = from_fn(|k| {
        whole(&from_fn(|b| from_fn(|l| u32::from_le_bytes(from_fn(|i| from(k, 32 * b + 4 * l + i))))))
    });
    // Bytes 2 k and 2 k + 1 of 32 values, then byte k of all 64.
    let two: [[V; 2]; 2] =
        from_fn(|k| from_fn(|h| _mm512_permutex2var_epi8(x[2 * h], index[k], x[2 * h + 1])));
    let byte = [
        _mm512_shuffle_i64x2::<0x44>(two[0][0], two[0][1]),
        _mm512_shuffle_i64x2::<0xee>(two[0][0], two[0][1]),
        _mm512_shuffle_i64x2::<0x44>(two[1][0], two[1][1]),
    ];
    from_fn(|b| !_mm512_testn_epi8_mask(byte[b / 8], _mm512_set1_epi8((1u8 << (b % 8)) as i8)))
}
