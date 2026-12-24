//! Reed-Solomon encoding of the rows, in bulk, and the byte string of a column.
//! The bulk encoder is an additive FFT on byte planes. A vector holds one byte of eight rows at eight positions, one position in each
//! 64-bit lane, so a product with a constant of F is a few 8 x 8 bit matrices, and its output is laid out as eight hash inputs.
use crate::small::Small;
use std::arch::x86_64::*;

type Z = __m512i;

/// r rows of k coefficients in the novel basis; row i is coef[i * k..][..k]
pub struct Rows<'a> {
    pub f: &'a Small,
    pub r: usize,
    pub k: usize,
    pub coef: Vec<u32>,
}
impl Rows<'_> {
    /// the r values at one position
    pub fn column(&self, x: u32) -> Vec<u32> {
        let b = self.f.novel_at(x, self.k);
        self.coef.chunks(self.k).map(|c| self.f.dot(c, &b)).collect()
    }
}
/// A column is hashed as ceil(r / 8) * l bytes (rows are padded with zeros to a multiple of 8).
pub fn column_len(r: usize, l: u32) -> usize {
    r.div_ceil(8) * l as usize
}
/// Index in the byte string (8 * byte + bit) of bit b of row i. For each group of eight rows come first the whole bytes of their
/// values, lowest bytes first. After all groups come the l mod 8 top bits, with one byte for each group and bit.
pub fn column_bit(r: usize, l: u32, i: usize, b: u32) -> usize {
    let (whole, top, g, e, b) = (l as usize / 8, l as usize % 8, i / 8, i % 8, b as usize);
    if b < 8 * whole {
        8 * (8 * (g * whole + b / 8) + e) + b % 8
    } else {
        8 * (8 * whole * r.div_ceil(8) + g * top + b % 8) + 7 - e
    }
}
pub fn column_bytes(v: &[u32], l: u32) -> Vec<u8> {
    let mut o = vec![0; column_len(v.len(), l)];
    for (i, x) in v.iter().enumerate() {
        for b in 0..l {
            let p = column_bit(v.len(), l, i, b);
            o[p / 8] |= ((x >> b & 1) as u8) << (p % 8);
        }
    }
    o
}

/// the matrices of the product with one constant: entry 4 k + j takes byte j to byte k
type Mat = [u64; 16];
fn matrix(f: &Small, c: u32) -> Mat {
    let mut m = [0; 16];
    for b in 0..f.l {
        let y = f.mul(c, 1 << b);
        for o in 0..f.l {
            m[(o / 8 * 4 + b / 8) as usize] |= ((y >> o & 1) as u64) << (8 * (7 - o % 8) + b % 8);
        }
    }
    m
}
fn xor(a: &Mat, b: &Mat) -> Mat {
    std::array::from_fn(|i| a[i] ^ b[i])
}

/// Encodes chunks of 8 * 2^c positions. Lane q of point j in chunk n is the position (8 n + q) 2^c + j.
pub struct Encoder {
    l: usize,
    groups: usize,
    k: usize,
    /// 2^m >= k
    m: usize,
    pub c: usize,
    /// 64-bit words in a column with its suffix
    pub words: usize,
    /// plane p of coefficient j of group g, at (g k + j) * 4 + p
    coef: Vec<u64>,
    /// For long rows: the same for eight groups, one in each lane. The top three levels run on these, and a transposition follows.
    wide: Vec<[Z; 4]>,
    /// unit[b][i]: s_b(2^i); inner[b][t]: s_b(t 2^(b+1)); lane[b]: s_b(q 2^c) in lane q
    unit: Vec<Vec<Mat>>,
    inner: Vec<Vec<Mat>>,
    lane: Vec<[Z; 16]>,
    fixed: Vec<u64>,
}
/// a worker's memory; out[j * words + w] is word w of point j
pub struct Buffers {
    pub out: Vec<Z>,
    top: Vec<Z>,
    work: Vec<Z>,
}

impl Encoder {
    /// 'suffix' follows every column and fills its last word; c is at most 'most'
    pub fn new(rows: &Rows, suffix: &[u8], most: usize) -> Encoder {
        let (f, l, k, groups) = (rows.f, rows.f.l as usize, rows.k, rows.r.div_ceil(8));
        let bytes = [&vec![0; groups * l][..], suffix].concat();
        assert!(bytes.len() % 8 == 0 && !suffix.is_empty() && (9..=28).contains(&l) && most >= 2);
        let fixed: Vec<u64> = bytes.chunks(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
        let m = (k.next_power_of_two().ilog2() as usize).max(3);
        // the output of a chunk should stay in cache
        let long = (64 * fixed.len()) << m > 2_000_000 && m >= 5 && m - 3 <= most;
        let c = if long { m - 3 } else { m.min(most) };
        let mut coef = vec![0u64; groups * k * 4];
        for i in 0..rows.r {
            for j in 0..k {
                for p in 0..4 {
                    coef[(i / 8 * k + j) * 4 + p] |= ((rows.coef[i * k + j] >> (8 * p) & 255) as u64) << (8 * (i % 8));
                }
            }
        }
        let lanes = |s: usize, j: usize, p: usize| unsafe {
            std::mem::transmute::<[u64; 8], Z>(std::array::from_fn(|e| *coef.get(((8 * s + e) * k + j) * 4 + p).unwrap_or(&0)))
        };
        let wide = (0..if long { groups.div_ceil(8) * k } else { 0 }).map(|i| std::array::from_fn(|p| lanes(i / k, i % k, p))).collect();
        let unit: Vec<Vec<Mat>> = (0..m).map(|b| (0..l).map(|i| matrix(f, f.sub[b][i])).collect()).collect();
        let at = |b: usize, x: usize| (0..l).filter(|i| x >> i & 1 == 1).fold([0; 16], |s, i| xor(&s, &unit[b][i]));
        let inner = (0..c).map(|b| (0..1 << (c - 1 - b)).map(|t| at(b, t << (b + 1))).collect()).collect();
        let lane = (0..m)
            .map(|b| {
                let q: [Mat; 8] = std::array::from_fn(|q| at(b, q << c));
                std::array::from_fn(|e| unsafe { std::mem::transmute::<[u64; 8], Z>(q.map(|x| x[e])) })
            })
            .collect();
        Encoder { l, groups, k, m, c, words: fixed.len(), coef, wide, unit, inner, lane, fixed }
    }
    pub fn chunk_len(&self) -> usize {
        8 << self.c
    }
    pub fn buffers(&self) -> Buffers {
        unsafe {
            let z = _mm512_setzero_si512();
            let out = (0..self.words << self.c).map(|i| _mm512_set1_epi64(self.fixed[i % self.words] as i64)).collect();
            Buffers { out, top: vec![z; self.groups << self.c], work: vec![z; 4 << self.m] }
        }
    }
    /// Runs f(buffers, i, part i of out) for all parts of this length, on all cores, each with one set of buffers.
    pub fn each<T: Send>(&self, out: &mut [T], len: usize, f: impl Fn(&mut Buffers, usize, &mut [T]) + Sync) {
        let parts = std::sync::Mutex::new(out.chunks_mut(len).enumerate());
        rayon::broadcast(|_| {
            let mut b = None;
            loop {
                let Some((i, o)) = parts.lock().unwrap().next() else { break };
                f(b.get_or_insert_with(|| self.buffers()), i, o);
            }
        });
    }
    /// Fills b.out with the columns of chunk n. Positions beyond the field wrap around.
    pub fn encode(&self, n: usize, b: &mut Buffers) {
        self.encode_with(n, b, |_, _| ())
    }
    /// The same, calling done(j, words) as soon as the points j .. j + 4 are ready
    #[inline(always)]
    pub fn encode_with(&self, n: usize, b: &mut Buffers, done: impl FnMut(usize, &[Z])) {
        unsafe {
            match self.l.div_ceil(8) {
                2 => self.run::<2>(n, b, done),
                3 => self.run::<3>(n, b, done),
                _ => self.run::<4>(n, b, done),
            }
        }
    }
    #[inline(always)]
    unsafe fn run<const P: usize>(&self, n: usize, buf: &mut Buffers, mut done: impl FnMut(usize, &[Z])) {
        let shift = self.upper::<P>(n, buf);
        for t in 0..1 << (self.c - 2) {
            self.lower::<P>(&shift, t, buf);
            done(4 * t, &buf.out[4 * t * self.words..][..4 * self.words]);
        }
    }
    /// all levels but the lowest two, one group of rows at a time
    unsafe fn upper<const P: usize>(&self, n: usize, buf: &mut Buffers) -> Vec<[Z; 16]> {
        let base = n << (self.c + 3);
        let shift: Vec<[Z; 16]> = (0..self.m)
            .map(|b| {
                let s = (0..self.l).filter(|i| base >> i & 1 == 1).fold([0; 16], |s, i| xor(&s, &self.unit[b][i]));
                plus(&self.lane[b], &s)
            })
            .collect();
        let work = buf.work.as_mut_ptr() as *mut [Z; P];
        let zero = [_mm512_setzero_si512(); P];
        if !self.wide.is_empty() {
            // lane 0 of 'shift' is the chunk's first position, and lane q adds q 2^c
            let at = |b: usize, q: usize| shift[b].map(|x| _mm512_permutexvar_epi64(_mm512_set1_epi64(q as i64), x));
            let (m, n) = (self.m, 1 << self.c);
            let (top, lo, hi) = (at(m - 1, 0), [at(m - 2, 0), at(m - 3, 0), at(m - 3, 2)], [at(m - 2, 4), at(m - 3, 4), at(m - 3, 6)]);
            for (s, co) in self.wide.chunks(self.k).enumerate() {
                for j in 0..n {
                    let mut x = [zero; 8];
                    for q in 0..4 {
                        x[q] = std::array::from_fn(|p| co.get_unchecked(j + q * n)[p]);
                        x[q + 4] = x[q];
                        if let Some(h) = co.get(j + (q + 4) * n) {
                            let h = std::array::from_fn(|p| h[p]);
                            mul_add(&mut x[q], &top, &h);
                            x[q + 4] = sum(&x[q], &h);
                        }
                    }
                    let (a, b) = (four(&lo, [x[0], x[1], x[2], x[3]]), four(&hi, [x[4], x[5], x[6], x[7]]));
                    for p in 0..P {
                        let t = transpose([a[0][p], a[1][p], a[2][p], a[3][p], b[0][p], b[1][p], b[2][p], b[3][p]]);
                        for e in 0..8 {
                            (*work.add(e * n + j))[p] = t[e];
                        }
                    }
                }
                for g in 8 * s..self.groups.min(8 * s + 8) {
                    self.fft::<P>(work.add(g % 8 * n), &shift, self.c, 0, g, buf);
                }
            }
            return shift;
        }
        for g in 0..self.groups {
            let co = |j: usize| -> [Z; P] {
                std::array::from_fn(|p| _mm512_set1_epi64(*self.coef.get_unchecked((g * self.k + j) * 4 + p) as i64))
            };
            // above level c every lane keeps only the half that holds its positions
            let (mut level, half, m) = (self.m - 1, 1 << (self.m - 1), shift[self.m - 1]);
            let both = self.c == self.m;
            let pairs = self.k.saturating_sub(half);
            for j in 0..pairs {
                let (mut lo, hi) = (co(j), co(j + half));
                mul_add(&mut lo, &m, &hi);
                *work.add(j) = lo;
                if both {
                    *work.add(j + half) = sum(&lo, &hi);
                }
            }
            for j in pairs..half {
                let lo = if j < self.k { co(j) } else { zero };
                *work.add(j) = lo;
                if both {
                    *work.add(j + half) = lo;
                }
            }
            while level > self.c {
                level -= 1;
                let m = shift[level];
                for j in 0..1 << level {
                    let (mut lo, hi) = (*work.add(j), *work.add(j + (1 << level)));
                    mul_add(&mut lo, &m, &hi);
                    *work.add(j) = lo;
                }
            }
            for t in 0..1 << (self.c - level) {
                self.fft::<P>(work, &shift, level, t, g, buf);
            }
        }
        shift
    }
    /// the levels from 'level' - 1 down to 2 on the points t 2^level .., which then move to their places in the output
    unsafe fn fft<const P: usize>(&self, work: *mut [Z; P], shift: &[[Z; 16]], level: usize, t: usize, g: usize, buf: &mut Buffers) {
        let d = work.add(t << level);
        let at = |b: usize, t: usize| plus(shift.get_unchecked(b), self.inner.get_unchecked(b).get_unchecked(t));
        let (out, top, whole) = (buf.out.as_mut_ptr().add(g * (self.l / 8)), buf.top.as_mut_ptr().add(g), self.l % 8 == 0);
        let put = |j: usize, x: [Z; P]| {
            for p in 0..P - 1 {
                *out.add(j * self.words + p) = x[p];
            }
            *if whole { out.add(j * self.words + P - 1) } else { top.add(j * self.groups) } = x[P - 1];
        };
        if level == 2 {
            for j in 0..4 {
                put(4 * t + j, *d.add(j));
            }
        } else if level == 3 {
            let m = at(2, t);
            for j in 0..4 {
                let (mut lo, hi) = (*d.add(j), *d.add(j + 4));
                mul_add(&mut lo, &m, &hi);
                put(8 * t + j, lo);
                put(8 * t + j + 4, sum(&lo, &hi));
            }
        } else {
            let (m, q) = ([at(level - 1, t), at(level - 2, 2 * t), at(level - 2, 2 * t + 1)], 1 << (level - 2));
            if level == 4 {
                for j in 0..4 {
                    for (i, x) in four(&m, std::array::from_fn(|i| *d.add(j + 4 * i))).into_iter().enumerate() {
                        put(16 * t + j + 4 * i, x);
                    }
                }
            } else {
                for j in 0..q {
                    for (i, x) in four(&m, std::array::from_fn(|i| *d.add(j + q * i))).into_iter().enumerate() {
                        *d.add(j + q * i) = x;
                    }
                }
                for i in 0..4 {
                    self.fft(work, shift, level - 2, 4 * t + i, g, buf);
                }
            }
        }
    }
    /// The lowest two levels on the points 4 t .. 4 t + 4, for all groups. The top bits are transposed and joined, l mod 8 bytes for each group.
    unsafe fn lower<const P: usize>(&self, shift: &[[Z; 16]], t: usize, buf: &mut Buffers) {
        let m = [plus(&shift[1], &self.inner[1][t]), plus(&shift[0], &self.inner[0][2 * t]), plus(&shift[0], &self.inner[0][2 * t + 1])];
        let (out, top, w) = (buf.out.as_mut_ptr().add(4 * t * self.words), buf.top.as_ptr().add(4 * t * self.groups), self.words);
        if self.l % 8 == 0 {
            for g in 0..self.groups {
                let x = four::<P>(&m, std::array::from_fn(|i| *(out.add(i * w + g * P) as *const [Z; P])));
                for i in 0..4 {
                    *(out.add(i * w + g * P) as *mut [Z; P]) = x[i];
                }
            }
            return;
        }
        let (bits, unit) = (8 * (self.l % 8) as i64, _mm512_set1_epi64(0x8040201008040201u64 as i64));
        let (mut next, mut acc, mut at) = (self.groups * (P - 1), [_mm512_setzero_si512(); 4], 0);
        for g in 0..self.groups {
            let x = four::<P>(
                &m,
                std::array::from_fn(|i| {
                    std::array::from_fn(|p| if p < P - 1 { *out.add(i * w + g * (P - 1) + p) } else { *top.add(i * self.groups + g) })
                }),
            );
            let full = at + bits >= 64;
            let (up, down) = (_mm512_set1_epi64(at), _mm512_set1_epi64(64 - at));
            for i in 0..4 {
                for p in 0..P - 1 {
                    *out.add(i * w + g * (P - 1) + p) = x[i][p];
                }
                let y = _mm512_gf2p8affine_epi64_epi8::<0>(unit, x[i][P - 1]);
                acc[i] = _mm512_or_si512(acc[i], _mm512_sllv_epi64(y, up));
                if full {
                    *out.add(i * w + next) = acc[i];
                    acc[i] = _mm512_srlv_epi64(y, down);
                }
            }
            at = (at + bits) % 64;
            next += full as usize;
        }
        for i in 0..4 {
            *out.add(i * w + next) = _mm512_or_si512(acc[i], _mm512_set1_epi64(self.fixed[next] as i64));
        }
    }
}
/// an 8 x 8 matrix of 64-bit words
#[inline(always)]
unsafe fn transpose(x: [Z; 8]) -> [Z; 8] {
    let a: [Z; 8] =
        std::array::from_fn(|i| if i % 2 == 0 { _mm512_unpacklo_epi64(x[i], x[i + 1]) } else { _mm512_unpackhi_epi64(x[i - 1], x[i]) });
    let b: [Z; 8] = std::array::from_fn(|i| {
        if i & 2 == 0 {
            _mm512_shuffle_i64x2::<0x88>(a[i], a[i + 2])
        } else {
            _mm512_shuffle_i64x2::<0xdd>(a[i - 2], a[i])
        }
    });
    std::array::from_fn(|i| if i < 4 { _mm512_shuffle_i64x2::<0x88>(b[i], b[i + 4]) } else { _mm512_shuffle_i64x2::<0xdd>(b[i - 4], b[i]) })
}
/// two levels of butterflies
#[inline(always)]
unsafe fn four<const P: usize>(m: &[[Z; 16]; 3], [mut a, mut b, c, d]: [[Z; P]; 4]) -> [[Z; P]; 4] {
    mul_add(&mut a, &m[0], &c);
    mul_add(&mut b, &m[0], &d);
    let (mut c, d) = (sum(&a, &c), sum(&b, &d));
    mul_add(&mut a, &m[1], &b);
    mul_add(&mut c, &m[2], &d);
    [a, sum(&a, &b), c, sum(&c, &d)]
}
#[inline(always)]
unsafe fn plus(a: &[Z; 16], b: &Mat) -> [Z; 16] {
    std::array::from_fn(|i| _mm512_xor_si512(a[i], _mm512_set1_epi64(b[i] as i64)))
}
#[inline(always)]
unsafe fn sum<const P: usize>(a: &[Z; P], b: &[Z; P]) -> [Z; P] {
    std::array::from_fn(|p| _mm512_xor_si512(a[p], b[p]))
}
#[inline(always)]
unsafe fn mul_add<const P: usize>(acc: &mut [Z; P], m: &[Z; 16], x: &[Z; P]) {
    for k in 0..P {
        let t = |j: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x[j], m[4 * k + j]);
        acc[k] = _mm512_ternarylogic_epi64::<0x96>(acc[k], t(0), t(1));
        if P == 3 {
            acc[k] = _mm512_xor_si512(acc[k], t(2));
        }
        if P == 4 {
            acc[k] = _mm512_ternarylogic_epi64::<0x96>(acc[k], t(2), t(3));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bulk_agrees_with_columns() {
        for (l, r, k, most) in [
            (24, 40, 100, 9),
            (23, 24, 129, 5),
            (25, 19, 64, 9),
            (27, 145, 148, 6),
            (28, 9, 3, 4),
            (16, 8, 40, 2),
            (20, 17, 300, 8),
            (24, 8, 8, 3),
            (24, 440, 800, 12),
            (23, 290, 550, 12),
            (26, 200, 1024, 9),
            (23, 512, 1430, 12),
            (21, 632, 1260, 12),
        ] {
            let f = Small::new(l);
            let rows = Rows { f: &f, r, k, coef: (0..(r * k) as u32).map(|i| i.wrapping_mul(2654435761) >> (32 - l)).collect() };
            let suffix: Vec<u8> = (0..16 - column_len(r, l) % 8).map(|i| 3 + i as u8).collect();
            let e = Encoder::new(&rows, &suffix, most);
            let mut b = e.buffers();
            for n in [0, 5] {
                e.encode(n, &mut b);
                for (j, q) in [(0, 0), (1, 7), ((1 << e.c) - 1, 3), (2, 4)] {
                    let got: Vec<u8> = (0..e.words)
                        .flat_map(|w| unsafe { std::mem::transmute::<Z, [u64; 8]>(b.out[j * e.words + w]) }[q].to_le_bytes())
                        .collect();
                    assert_eq!(
                        got,
                        [column_bytes(&rows.column((((8 * n + q) << e.c) + j) as u32), l), suffix.clone()].concat(),
                        "{l} {r} {k}"
                    );
                }
            }
        }
    }
}
