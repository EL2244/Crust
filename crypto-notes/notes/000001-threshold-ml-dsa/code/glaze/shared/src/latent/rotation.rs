//! Glaze's rotation (specs/glaze.md): reflections in integer vectors from a public stream, their action on a secret
//! direction, and the matrix that the relation reads. The stream and the matrix are public, so they may take variable
//! time. All values are those of Glaze's integer programs. Floats propose a rounded value where their error cannot
//! change it, and the integer program decides the rest.
use crate::params::DIM;
use crate::params::ROTATION_BITS;
use core::hint::black_box;
use glaze::fixed;

#[cfg(all(target_arch = "x86", not(target_feature = "sse2")))]
compile_error!("the proposals need plain doubles, and so SSE2 on x86");

/// Bits after the point of the entries of a vector.
const ENTRY_BITS: u32 = 28;
/// The sum of squared norms from which an attempt is void.
const VOID: u128 = 37_600 << (2 * ENTRY_BITS);
/// Words that a source gives at a time.
pub const CHUNK: usize = 136;
/// The float 1.5 * 2^52 and its bits. Beside it a float holds an integer under 2^51 in its low bits.
const LARGE: f64 = 6_755_399_441_055_744.0;
const LARGE_BITS: i64 = 0x4338 << 48;

/// A source of public words.
pub trait Source {
    /// The next words.
    fn fill(&mut self, out: &mut [u64; CHUNK]);
}

/// The two normal values that Glaze's program gives for the words x >= 2^28 and y, with 48 bits after the point.
fn pair(x: u64, y: u64) -> (i128, i128) {
    const ONE: i128 = 1 << 48;
    fn mul(a: i128, b: i128) -> i128 {
        (a * b + ONE / 2) >> 48
    }
    let x = x as i128 + 1;
    let lead = 127 - x.leading_zeros() as i128;
    let m = (x << 48) >> lead;
    let t = ((m - ONE) << 48) / (m + ONE);
    let (mut term, mut sum) = (t, 0);
    for k in 0..16 {
        sum += term / (2 * k + 1);
        term = mul(term, mul(t, t));
    }
    let r = (((-2 * (2 * sum + (lead - 64) * 195_103_586_505_167)) as u128) << 48).isqrt() as i128;
    let v = (y >> 16) as i128;
    let (o, w) = (v / (ONE / 8), v % (ONE / 8));
    let a = mul(if o % 2 == 1 { ONE / 8 - w } else { w }, 1_768_559_438_007_110);
    let (mut c, mut s, mut tc, mut ts) = (ONE, a, ONE, a);
    for k in 1..9 {
        tc = -mul(tc, mul(a, a)) / ((2 * k - 1) * (2 * k));
        ts = -mul(ts, mul(a, a)) / ((2 * k) * (2 * k + 1));
        (c, s) = (c + tc, s + ts);
    }
    let (c, s) = if o % 2 == 1 { (s, c) } else { (c, s) };
    let (c, s) = [(c, s), (-s, c), (-c, -s), (s, -c)][o as usize / 2];
    (mul(r, c), mul(r, s))
}

/// An integer under 2^51 as a float.
#[inline(always)]
fn float(x: u64) -> f64 {
    f64::from_bits(x | LARGE_BITS as u64) - LARGE
}

/// The radius and the two normal values for the words x and y, in floats: sqrt(-2 ln((x + 1) / 2^64)), and that times
/// the cosine and the sine of 2 pi (y >> 16) / 2^48. The square of the radius errs by under 2^-45, and cosine and sine
/// by under 2^-48.
#[inline(always)]
fn estimate(x: u64, y: u64) -> (f64, f64, f64) {
    const LOG: [f64; 9] =
        [1.0, 1.0 / 3.0, 0.2, 1.0 / 7.0, 1.0 / 9.0, 1.0 / 11.0, 1.0 / 13.0, 1.0 / 15.0, 1.0 / 17.0];
    const TURN: f64 = core::f64::consts::TAU / (1u64 << 48) as f64;
    // x + 1 = m 2^e with m from the root of 1/2 to the root of 2, and ln m = 2 atanh((m - 1) / (m + 1)).
    let u = (float(x >> 32) * (1u64 << 32) as f64 + float((x & 0xffff_ffff).wrapping_add(1))).to_bits();
    let e = u.wrapping_sub(core::f64::consts::FRAC_1_SQRT_2.to_bits()) >> 52;
    let m = f64::from_bits(u.wrapping_sub(e << 52));
    let t = (m - 1.0) / (m + 1.0);
    let mut sum = LOG[8];
    for k in (0..8).rev() {
        sum = sum * (t * t) + LOG[k];
    }
    let r = (-2.0 * (2.0 * t * sum + (float(e) - 64.0) * core::f64::consts::LN_2)).max(0.0).sqrt();
    let (o, w) = (y >> 61, (y >> 16) & ((1 << 45) - 1));
    let odd = (o & 1).wrapping_neg();
    let a = float((w ^ odd).wrapping_add(odd & ((1 << 45) + 1))) * TURN;
    let (mut c, mut s) = (1.0, 1.0);
    for k in (1..8).rev() {
        c = 1.0 - c * (a * a) * (1.0 / ((2 * k - 1) * (2 * k)) as f64);
        s = 1.0 - s * (a * a) * (1.0 / ((2 * k) * (2 * k + 1)) as f64);
    }
    // The eighth of the circle swaps the two and sets their signs.
    let (c, s) = ((r * c).to_bits(), (r * a * s).to_bits());
    let swap = ((o ^ (o >> 1)) & 1).wrapping_neg() & (c ^ s);
    let (first, second) = (o.wrapping_add(2) >> 2 << 63, o >> 2 << 63);
    (r, f64::from_bits(c ^ swap ^ first), f64::from_bits(s ^ swap ^ second))
}

/// The value g rounded to 28 bits, and whether the program's value may round otherwise. The program errs by under
/// 2^-41.1 / r through its logarithm and 2^-41.3 through its sine and cosine, so 2^-40 (1 + 1 / r) covers both errors.
#[inline(always)]
fn rounded(g: f64, r: f64) -> (i64, bool) {
    let g = g * (1 << ENTRY_BITS) as f64;
    let near = g + LARGE;
    let room = 0.5 - (g - (near - LARGE)).abs();
    ((near.to_bits() as i64).wrapping_sub(LARGE_BITS), room * r <= (r + 1.0) * (1.0 / 4096.0))
}

/// The two values that floats propose for the words x and y, and whether the program must decide.
#[inline(always)]
fn propose(x: u64, y: u64) -> (i64, i64, bool) {
    let (r, a, b) = estimate(x, y);
    let ((a, one), (b, two)) = (rounded(a, r), rounded(b, r));
    (a, b, one | two)
}

/// The pairs of normal values of a source, rounded to 28 bits.
pub struct Pairs<S> {
    source: S,
    words: [u64; CHUNK],
    values: [i64; CHUNK],
    at: usize,
}

impl<S: Source> Pairs<S> {
    /// At the start of a source.
    pub fn new(source: S) -> Pairs<S> {
        Pairs { source, words: [0; CHUNK], values: [0; CHUNK], at: CHUNK }
    }

    #[inline(never)]
    fn refill(&mut self) {
        const DOWN: u32 = 48 - ENTRY_BITS;
        self.source.fill(&mut self.words);
        self.at = 0;
        let mut open = [false; CHUNK / 2];
        for i in 0..CHUNK / 2 {
            let (a, b, close) = propose(self.words[2 * i], self.words[2 * i + 1]);
            self.values[2 * i] = a;
            self.values[2 * i + 1] = b;
            open[i] = close;
        }
        for i in 0..CHUNK / 2 {
            if open[i] {
                let (a, b) = pair(self.words[2 * i], self.words[2 * i + 1]);
                self.values[2 * i] = ((a + (1 << (DOWN - 1))) >> DOWN) as i64;
                self.values[2 * i + 1] = ((b + (1 << (DOWN - 1))) >> DOWN) as i64;
            }
        }
    }

    /// The first word of the next two, which give no pair.
    pub fn word(&mut self) -> u64 {
        if self.at == CHUNK {
            self.refill();
        }
        self.at += 2;
        self.words[self.at - 2]
    }

    /// The next pair. Two words whose first is below 2^28 are passed over.
    #[inline(always)]
    fn pair(&mut self) -> (i64, i64) {
        while self.word() < 1 << 28 {}
        (self.values[self.at - 2], self.values[self.at - 1])
    }
}

/// The reflections of one rotation.
pub struct Rotation {
    /// v_0, v_1, ..., one after the other. v_t acts on the coordinates t to 256.
    vectors: Vec<i64>,
    /// <v_t, v_t>.
    squares: Vec<i128>,
    /// The sum of the squared norms of the kept vectors x_t.
    norms: u128,
}

/// The place of v_t among the vectors.
const fn start(t: usize) -> usize {
    t * (2 * DIM + 1 - t) / 2
}

/// Columns that pass through the reflections together.
const WIDE: usize = 8;
/// One row of such columns.
type Row = [i64; WIDE];

/// A value at the start of a line of the cache.
#[repr(align(64))]
struct Aligned<T>(T);

/// The product of the low 32 bits of a and b, as signed numbers.
#[inline(always)]
fn narrow(a: i64, b: i64) -> i64 {
    (a as i32 as i64).wrapping_mul(b as i32 as i64)
}

/// Takes high w_i from each row i.
#[inline(never)]
fn lower(rows: &mut [Row], w: &[i64], high: &Row) {
    let w = &w[..rows.len()];
    for i in 0..rows.len() {
        let (row, a) = (&mut rows[i], black_box([w[i]; 4]));
        for c in 0..WIDE {
            row[c] = row[c].wrapping_sub(narrow(high[c], a[c % 4]));
        }
    }
}

/// Takes ((low w_i + 2^19) >> 20) + 2^40 from each row i, for w under 2^28 and low under 2^31 in size. The new rows,
/// read as floats, are integers plus base, and the sweep gives the inner products of these integers with next.
#[inline(never)]
fn sweep(rows: &mut [Row], w: &[i64], next: &[f64], low: &Row, base: f64) -> [f64; WIDE] {
    let (w, next, mut sums) = (&w[..rows.len()], &next[..rows.len()], [0.0; WIDE]);
    for i in 0..rows.len() {
        // The barrier keeps the compiler at products of 32 bits, across the columns of one row.
        let (row, a) = (&mut rows[i], black_box([w[i]; 4]));
        for c in 0..WIDE {
            let part = narrow(low[c], a[c % 4]).wrapping_add((1 << 60) + (1 << 19)) as u64 >> 20;
            row[c] = row[c].wrapping_sub(part as i64);
            sums[c] += (f64::from_bits(row[c] as u64) - base) * next[i];
        }
    }
    sums
}

/// Writes the next m values from a place on, and gives their squared norm. An odd length writes one value too many, over
/// which the next vector is written.
fn vector<S: Source>(pairs: &mut Pairs<S>, vectors: &mut [i64], at: usize, m: usize) -> u128 {
    for i in 0..m.div_ceil(2) {
        let (a, b) = pairs.pair();
        vectors[at + 2 * i] = a;
        vectors[at + 2 * i + 1] = b;
    }
    let mut n2 = 0u128;
    for i in 0..m {
        n2 = n2.wrapping_add(vectors[at + i].wrapping_mul(vectors[at + i]) as u128);
    }
    n2
}

impl Rotation {
    /// Reads normal vectors of lengths 257 down to 1, each drawn again while its norm is below half the root of its
    /// length.
    pub fn read<S: Source>(pairs: &mut Pairs<S>) -> Rotation {
        let mut vectors = vec![0i64; start(DIM) + 1];
        let mut squares = Vec::with_capacity(DIM);
        let mut norms = 0;
        for t in 0..DIM {
            let (at, m) = (start(t), DIM - t);
            let mut n2 = vector(pairs, &mut vectors, at, m);
            while 4 * n2 < (m as u128) << (2 * ENTRY_BITS) {
                n2 = vector(pairs, &mut vectors, at, m);
            }
            let (x, r) = (vectors[at], (4 * n2).isqrt().div_ceil(2) as i64);
            vectors[at] = if x >= 0 { x + r } else { x - r };
            squares.push(n2 as i128 + r as i128 * (r as i128 + 2 * x.abs() as i128));
            norms += n2;
        }
        Rotation { vectors, squares, norms }
    }

    /// The vector v_t. Its first entry has the sign s_t.
    pub fn reflection(&self, t: usize) -> &[i64] {
        &self.vectors[start(t)..start(t + 1)]
    }

    /// Whether the squared norms sum to 37,600 or more.
    pub fn void(&self) -> bool {
        self.norms >= VOID
    }

    /// Sets the squared norms to the bound, as a toss does with a tiny chance.
    #[cfg(feature = "lab")]
    pub(crate) fn lengthen(&mut self) {
        self.norms = VOID;
    }

    /// O y for a secret vector y with 80 bits after the point and norm at most 1, at the same precision.
    pub fn apply(&self, y: &[i128]) -> Vec<i128> {
        let mut z = Vec::with_capacity(DIM);
        for i in 0..DIM {
            z.push(if self.vectors[start(i)] >= 0 { -y[i] } else { y[i] });
        }
        for t in (0..DIM).rev() {
            let v = self.reflection(t);
            let mut dot: i128 = 0;
            for i in 0..v.len() {
                dot = dot.wrapping_add((v[i] as i128).wrapping_mul(z[t + i]));
            }
            let alpha = fixed::mul_div(dot.wrapping_add(dot), 1i128 << 40, self.squares[t]);
            for i in 0..v.len() {
                z[t + i] =
                    z[t + i].wrapping_sub(alpha.wrapping_mul(v[i] as i128).wrapping_add(1 << 39) >> 40);
            }
        }
        z
    }

    /// The computed matrix with 40 bits after the point, row by row: the reflections in w_t = round(v_t / 8) act on the
    /// columns of the identity. Column j starts at -s_j e_j, and reflections past j leave it alone. A reflection takes
    /// (alpha w_t + 2^19) >> 20 from a column y, for alpha = 2^21 <w_t, y> / <w_t, w_t> cut toward zero. In floats this
    /// quotient errs by under 2^-12, since y has norm 2^40 and w_t at least 2^24.4 times the root of its length. Within
    /// guard of an integer other than zero it is computed in integers.
    fn computed(&self, guard: f64) -> Vec<i64> {
        let (mut w, mut floats) = (vec![0i64; start(DIM)], vec![0.0; start(DIM)]);
        let (mut squares, mut inverses) = ([0i128; DIM], [0.0; DIM]);
        for t in 0..DIM {
            for i in start(t)..start(t + 1) {
                w[i] = (self.vectors[i] + 4) >> 3;
                floats[i] = w[i] as f64;
                squares[t] += w[i] as i128 * w[i] as i128;
            }
            inverses[t] = (1 << 21) as f64 / squares[t] as f64;
        }
        let mut out = vec![0i64; DIM * DIM];
        for first in (0..DIM).step_by(WIDE) {
            let last = DIM.min(first + WIDE) - 1;
            // At step t the rows below row t hold their values plus zero, and the others are not yet written.
            let (mut room, mut zero) = (Aligned([[LARGE_BITS; WIDE]; DIM]), LARGE_BITS);
            let (rows, mut sums) = (&mut room.0, [0.0; WIDE]);
            for t in (0..last + 1).rev() {
                let (head, mut top) = (w[start(t)], [0i64; WIDE]);
                if t >= first {
                    top[t - first] = if head >= 0 { -1 << 40 } else { 1 << 40 };
                }
                let (mut alpha, mut short) = ([0i64; WIDE], true);
                for c in 0..WIDE {
                    let q = (sums[c] + (top[c] as f64) * floats[start(t)]) * inverses[t];
                    alpha[c] = q as i64;
                    let part = (q - alpha[c] as f64).abs();
                    if (part < guard && alpha[c] != 0) || part > 1.0 - guard {
                        let mut dot = head as i128 * top[c] as i128;
                        for i in t + 1..DIM {
                            dot += w[start(t) + i - t] as i128 * (rows[i][c] - zero) as i128;
                        }
                        alpha[c] = ((dot << 21) / squares[t]) as i64;
                    }
                    top[c] -= (alpha[c] * head + (1 << 19)) >> 20;
                    short &= alpha[c] == alpha[c] as i32 as i64;
                }
                // A factor past 32 bits, under 2^38, acts in two parts.
                if !short {
                    let mut high = alpha;
                    for c in 0..WIDE {
                        (high[c], alpha[c]) = (alpha[c] >> 20, alpha[c] & 0xf_ffff);
                    }
                    lower(&mut rows[t + 1..], &w[start(t) + 1..], &high);
                }
                // Entry 1 of the next vector meets row t. The step at t = 0 has none, and its products are dropped.
                let next = if t > 0 { start(t - 1) + 1 } else { 0 };
                zero -= 1 << 40;
                let base = f64::from_bits(zero as u64);
                sums = sweep(&mut rows[t + 1..], &w[start(t) + 1..], &floats[next + 1..], &alpha, base);
                for c in 0..WIDE {
                    sums[c] += top[c] as f64 * floats[next];
                    rows[t][c] = top[c] + zero;
                }
            }
            for i in 0..DIM {
                for j in first..last + 1 {
                    out[i * DIM + j] = rows[i][j - first] - zero;
                }
            }
        }
        out
    }

    /// The computed matrix times 2^24, rounded to nearest, row by row.
    pub fn matrix(&self) -> Vec<i32> {
        const DOWN: u32 = 40 - ROTATION_BITS;
        let computed = self.computed(1.0 / 2048.0);
        let mut out = vec![0i32; DIM * DIM];
        for i in 0..DIM * DIM {
            out[i] = (computed[i].wrapping_add(1 << (DOWN - 1)) >> DOWN) as i32;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use glaze::draw::Draw;

    impl Source for Draw {
        fn fill(&mut self, out: &mut [u64; CHUNK]) {
            out.iter_mut().for_each(|w| *w = self.u64());
        }
    }

    /// Words at both ends of each binade and of each eighth of the circle, words with short radii, and random ones.
    fn edges(d: &mut Draw) -> Vec<(u64, u64)> {
        let (mut xs, mut ys) = (vec![u64::MAX], Vec::new());
        for e in 28..64 {
            let root = (2f64.powi(e) * 2f64.sqrt()) as u64;
            xs.extend([1 << e, (2u64 << e).wrapping_sub(2), root - 2, root, u64::MAX - (1 << (e - 28))]);
            xs.extend((0..40).map(|_| (d.u64() >> (63 - e)) | 1 << e));
            xs.extend((0..40).map(|_| !(d.u64() >> (e - 27))));
        }
        for o in 0..8u64 {
            ys.extend([
                o << 61,
                (o << 61) + (1 << 16),
                (o << 61) + ((1 << 61) - 1),
                (o << 61) | d.u64() >> 3,
            ]);
        }
        let mut all: Vec<_> = xs.iter().flat_map(|&x| ys.iter().map(move |&y| (x, y))).collect();
        all.extend((0..300_000).map(|_| (d.u64() | 1 << 28, d.u64())));
        all
    }

    /// The floats stay within a quarter of the room that rounded leaves, and a value that they decide is the program's.
    #[test]
    fn floats_decide_only_what_the_program_gives() {
        let (mut worst, mut open, mut wrong) = (0f64, 0, 0);
        let all = edges(&mut Draw::new("pingo/test", &[b"pairs"]));
        for &(x, y) in &all {
            let ((r, a, b), exact) = (estimate(x, y), pair(x, y));
            for (g, e) in [(a, exact.0), (b, exact.1)] {
                worst = worst.max((g - e as f64 / 2f64.powi(48)).abs() * r / (r + 1.0));
                let (value, unsure) = rounded(g, r);
                let right = value as i128 == (e + (1 << 19)) >> 20;
                assert!(right || unsure, "{x} {y}");
                (open, wrong) = (open + unsure as usize, wrong + !right as usize);
            }
        }
        // The control: with no second look some values would differ.
        assert!(
            worst < 2f64.powi(-42) && wrong > 0 && open < all.len() / 4,
            "{} {open} {wrong}",
            worst.log2()
        );
    }

    /// The matrix is the same if each factor is computed in integers. With no guard, a factor beside an integer errs.
    #[test]
    fn the_guard_of_the_matrix_is_wide_enough() {
        let mut differ = 0;
        for s in 0..40 {
            let (r, _, _) = both(&[s; 32]);
            let exact = r.computed(1.0);
            assert!(exact == r.computed(1.0 / 2048.0) && exact == r.computed(1.0 / 65536.0));
            differ += (exact != r.computed(0.0)) as usize;
        }
        assert!(differ > 0);
    }

    /// The stream, and the name for the dither, of Glaze's rotation for a seed, party 0 and attempt 0.
    fn both(seed: &[u8; 32]) -> (Rotation, glaze::rotation::Rotation, Vec<u8>) {
        let zero = 0u64.to_le_bytes();
        let ours = Rotation::read(&mut Pairs::new(Draw::new("glaze/rotation", &[seed, &zero, &zero])));
        let mut name = Vec::new();
        for part in [&seed[..], &zero, &zero] {
            name.extend_from_slice(&(part.len() as u64).to_le_bytes());
            name.extend_from_slice(part);
        }
        (ours, glaze::rotation::Rotation::expand(seed, 0, 0), name)
    }

    #[test]
    fn vectors_action_and_matrix_are_those_of_glaze() {
        let mut d = Draw::new("pingo/test", &[b"rotation"]);
        for s in 0..6 {
            let (ours, theirs, name) = both(&[s; 32]);
            for t in 0..DIM {
                assert_eq!(ours.reflection(t), theirs.reflection(t));
            }
            let y = crate::latent::fix(&mut d);
            assert_eq!(ours.apply(&y.direction), theirs.apply(&y.direction));
            // Glaze rounds the same columns to 14 bits under a dither of 26 bits.
            let (cols, rounded, matrix) = (ours.computed(1.0 / 2048.0), theirs.rounded(), ours.matrix());
            let mut dither = Draw::new("glaze/rotation-round", &[&name]);
            for i in 0..DIM {
                for j in 0..DIM {
                    let mut b = [0u8; 4];
                    dither.fill(&mut b);
                    let u = (u32::from_le_bytes(b) & ((1 << 26) - 1)) as i64;
                    assert_eq!((cols[i * DIM + j] + u) >> 26, rounded[i * DIM + j] as i64);
                    assert!((cols[i * DIM + j] - ((matrix[i * DIM + j] as i64) << 16)).abs() <= 1 << 15);
                }
            }
            assert!(!ours.void() && ours.norms > 31_000 << 56);
        }
    }

    #[test]
    fn void_begins_at_the_bound() {
        let mut t = crate::latent::twist(&[9; 64], 0, 0, 0);
        assert!(!t.void());
        t.rotation.norms = (37_600 << 56) - 1;
        assert!(!t.void());
        t.rotation.norms = 37_600 << 56;
        assert!(t.void());
    }
}
