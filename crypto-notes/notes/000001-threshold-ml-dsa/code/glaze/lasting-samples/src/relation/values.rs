//! The places of the values, limbs, and the witness.
use super::{Numbers, Pre, Statement};
use core::hint::black_box;
use glaze::fixed;
use glaze::ring;
use glaze::tables::{HIGH, LOW};
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// Entries of the direction.
pub const DIM: usize = 257;
/// The bound on the length of the direction.
pub const NORM: i64 = 4101;
/// Rows of the test, and entries that it reads.
pub const ROWS: usize = 59;
/// The direction, kappa and six roots.
pub const TESTED: usize = DIM + 128 + 6;

/// The numbers of the values.
pub mod at {
    /// The direction (257), which opens the leaf.
    pub const A: usize = 0;
    /// kappa (128).
    pub const KAPPA: usize = 257;
    /// The bits of j and then of j', lowest first (10).
    pub const BITS: usize = 385;
    /// The share of u.
    pub const E: usize = 395;
    /// The shares of mu (4).
    pub const MU: usize = 396;
    /// y (59), which opens the first stage.
    pub const Y: usize = 400;
    /// The sign.
    pub const SIGN: usize = 459;
    /// The roots (6).
    pub const ROOTS: usize = 460;
    /// top, which opens the second stage.
    pub const TOP: usize = 466;
    /// The products of bits (3).
    pub const JOINS: usize = 467;
    /// The radius.
    pub const RADIUS: usize = 470;
    /// The bit beta.
    pub const BETA: usize = 471;
    /// The limbs, range by range.
    pub const LIMBS: usize = 472;
}

/// The ranges, in their order.
pub mod range {
    /// The rest of the norm of the direction.
    pub const GAP: usize = 0;
    /// The rest of the norm of kappa.
    pub const KAPPA: usize = 1;
    /// The distance from the lower end.
    pub const LOW: usize = 2;
    /// The rest of the distance from the upper end.
    pub const HIGH: usize = 3;
    /// x_1.
    pub const X1: usize = 4;
    /// x'_1.
    pub const OTHER: usize = 5;
    /// n_a.
    pub const NA: usize = 6;
    /// e_a.
    pub const EA: usize = 7;
    /// n_b.
    pub const NB: usize = 8;
    /// n_0.
    pub const N0: usize = 9;
    /// The slack.
    pub const SLACK: usize = 10;
}

/// A range: its first limb, the weights, the least value, and the weight of the free bit or 0.
#[derive(Clone)]
pub struct Range {
    /// The place of the first limb.
    pub first: usize,
    /// The weights.
    pub weights: Vec<i64>,
    /// The offset.
    pub least: i64,
    /// The free bit.
    pub free: i64,
}

fn plain(n: usize) -> Vec<i64> {
    let mut out = Vec::with_capacity(n + 1);
    for i in 0..n {
        out.push(1 << (2 * i));
    }
    out
}

/// The weights of the limbs and of the free bit for [0, top].
pub fn with_free_bit(top: i64) -> (Vec<i64>, i64) {
    let mut n = 1;
    while 2 << (2 * n) <= top {
        n += 1;
    }
    let (mut weights, last) = (plain(n - 1), 1 << (2 * (n - 1)));
    let third = (top - last + 1) / 3;
    let w = if third < last { third } else { last };
    weights.push(w);
    (weights, top - last + 1 - 3 * w)
}

/// All ranges of a row.
pub fn ranges(numbers: &Numbers) -> Vec<Range> {
    let (counts, mut out, mut first) =
        ([3, 0, 7, 4, 8, 8, 10, 8, 8, 10, 0], Vec::with_capacity(11), at::LIMBS);
    let least = [0, 0, 0, 0, 0, 0, -1_200_000, -(1 << 15), -(1 << 15), -(1 << 19), -numbers.slack];
    for r in 0..counts.len() {
        let (mut weights, mut free) = (plain(counts[r]), 0);
        if r == range::NA {
            weights.push(450_475);
        }
        if counts[r] == 0 {
            (weights, free) = with_free_bit(if r == range::KAPPA { 31 } else { 2 * numbers.slack });
        }
        let count = weights.len();
        out.push(Range { first, weights, least: least[r], free });
        first += count;
    }
    out
}

/// The count of listed values.
pub fn count(numbers: &Numbers) -> usize {
    let ranges = ranges(numbers);
    ranges[range::SLACK].first + ranges[range::SLACK].weights.len()
}

/// The residue of an integer below 2^61 in size, in fixed time.
pub fn residue(x: i64) -> Fp {
    Fp::reduce((x as u64).wrapping_add(P << 18))
}

/// All ones if a > b, for numbers below 2^62 in size.
fn above(a: i64, b: i64) -> i64 {
    black_box(b.wrapping_sub(a) >> 63)
}

/// Writes the limbs of a value, and gives 0 just if it lies in the range. The highest limbs are taken as small as can
/// be.
pub fn spell(value: i64, r: &Range, w: &mut [Fp]) -> u64 {
    let (mut v, mut below) = (value.wrapping_sub(r.least), 0);
    for i in 0..r.weights.len() {
        below += 3 * r.weights[i];
    }
    v = v.wrapping_sub(above(v, below) & r.free);
    for step in 1..r.weights.len() {
        let i = r.weights.len() - step;
        below -= 3 * r.weights[i];
        let mut limb = 0i64;
        for t in 0..3 {
            limb = limb.wrapping_sub(above(v, below + t * r.weights[i]));
        }
        v = v.wrapping_sub(limb.wrapping_mul(r.weights[i]));
        w[r.first + i] = Fp::residue(limb as u64);
    }
    w[r.first] = residue(v);
    (v >> 2) as u64
}

/// The integer root of what is left, which it takes off.
fn root(left: &mut i64) -> i64 {
    let r = fixed::isqrt((*left & !black_box(*left >> 63)) as u128) as i64;
    *left = left.wrapping_sub(r.wrapping_mul(r));
    r
}

/// The self-adjoint element with these coefficients.
pub fn whole(kappa: &[i64]) -> Zeroizing<[i64; 256]> {
    let mut out = Zeroizing::new([0i64; 256]);
    out[0] = kappa[0];
    for t in 1..128 {
        out[t] = kappa[t];
        out[256 - t] = kappa[t].wrapping_neg();
    }
    out
}

/// The values of a leaf.
pub fn leaf(kappa: &[i32; 128], pre: &Pre, w: &mut [Fp]) {
    for i in 0..DIM {
        w[at::A + i] = residue(pre.a[i] as i64);
    }
    for t in 0..128 {
        w[at::KAPPA + t] = residue(kappa[t] as i64);
    }
    for i in 0..10 {
        w[at::BITS + i] = Fp::residue((pre.j[i / 5] >> (i % 5) & 1) as u64);
    }
    w[at::E] = Fp::reduce(pre.e.to_u64());
    for j in 0..4 {
        w[at::MU + j] = Fp::reduce(pre.mu[j].to_u64());
    }
}

/// 1 if x = y, else 0.
fn equal(x: i64, y: i64) -> i64 {
    let d = x ^ y;
    !black_box((d | d.wrapping_neg()) >> 63) & 1
}

/// top and the ends of the shell.
fn shell(st: &Statement, pre: &Pre) -> [i64; 3] {
    let first = (pre.j[0] as i64).wrapping_add(st.shifts[0] as i64) & 31;
    let second = (pre.j[1] as i64).wrapping_add(st.shifts[1] as i64) & 31;
    let top = equal(first, 31);
    let (named, mut out) = (first.wrapping_add(top.wrapping_mul(second)), [top, 0, 0]);
    for s in 0..LOW.len() {
        let here = equal(s as i64, named);
        out[1] = out[1].wrapping_add(here.wrapping_mul(LOW[s] as i64));
        out[2] = out[2].wrapping_add(here.wrapping_mul(HIGH[s] as i64));
    }
    out
}

/// <k, M a>.
fn form(m: &[i16], k: &[i64], a: &[i32; DIM]) -> i64 {
    let mut out = 0i64;
    for t in 0..DIM {
        let (row, mut sum) = (&m[t * DIM..(t + 1) * DIM], 0i32);
        for i in 0..DIM {
            sum = sum.wrapping_add((row[i] as i32).wrapping_mul(a[i]));
        }
        out = out.wrapping_add(k[t].wrapping_mul(sum as i64));
    }
    out
}

/// What a prover knows: all values but y and the sign, and the vector x as integers.
pub struct Witness {
    /// The values.
    pub values: Secret<Vec<Fp>>,
    /// The vector of the test.
    pub x: Secret<Vec<i32>>,
}

/// The witness, and 0 just if all ranges and equations hold.
pub fn witness(
    st: &Statement,
    split: &[Vec<i16>; 2],
    kappa: &[i32; 128],
    pre: &Pre,
    r: i64,
) -> (Witness, u64) {
    let (n, ranges) = (&st.numbers, ranges(&st.numbers));
    let (mut w, mut x) = (Secret::new(vec![Fp::ZERO; count(n)]), Secret::new(vec![0i32; TESTED]));
    leaf(kappa, pre, &mut w);
    // Each test below reads sizes that the earlier ones bound, and a sum may wrap only where one of them has failed.
    let mut off = ((pre.j[0] | pre.j[1]) >> 5) as u64 | (r >> 15) as u64;
    let (mut left, mut wide) =
        (Zeroizing::new([NORM * NORM, n.b * n.b / n.tau, 0]), Zeroizing::new([0i64; 128]));
    for i in 0..DIM + 128 {
        x[i] = if i < DIM { pre.a[i] } else { kappa[i - DIM] };
        let (v, side) = (x[i] as i64, (i >= DIM) as usize);
        off |= (v.wrapping_add(1 << 13) >> 14) as u64;
        left[side] = left[side].wrapping_sub(v.wrapping_mul(v).wrapping_mul(1 + (i > DIM) as i64));
    }
    for t in 0..128 {
        wide[t] = kappa[t] as i64 & !black_box((off | off.wrapping_neg()) as i64 >> 63);
    }
    let ends = Zeroizing::new(shell(st, pre));
    left[2] = ends[2].wrapping_sub(r);
    for g in 0..6 {
        x[DIM + 128 + g] = root(&mut left[[0, 0, 1, 1, 1, 2][g]]) as i32;
        w[at::ROOTS + g] = residue(x[DIM + 128 + g] as i64);
    }
    let (kc, mut k) =
        (Zeroizing::new(ring::mul_sparse(&st.c, &whole(&wide[..]))), Secret::new(vec![0i64; DIM]));
    let mut room = n.b * n.b;
    for t in 0..256 {
        k[t] = kc[t];
        room = room.wrapping_sub(kc[t].wrapping_mul(kc[t]));
    }
    k[256] = root(&mut room);
    let (first, second) = (form(&split[0], &k, &pre.a), form(&split[1], &k, &pre.a));
    let (all, na) = ((first << 4).wrapping_add(second), first.wrapping_add(1 << 15) >> 16);
    let n1 = all.wrapping_add(1 << 19) >> 20;
    (w[at::TOP], w[at::RADIUS], w[at::BETA]) = (residue(ends[0]), residue(r), residue(room & 1));
    for p in 0..3 {
        let b = at::BITS + [0, 5, 7][p];
        w[at::JOINS + p] = w[b] * w[b + 1];
    }
    let scaled = residue(n.m0) * residue(n1) + residue(n.m1) * w[at::RADIUS];
    let slack = Fp::reduce(st.score.to_u64()) - w[at::E] - residue(n.constant) + w[at::RADIUS] * scaled;
    let values = Zeroizing::new([
        left[0],
        left[1],
        r.wrapping_sub(ends[1]),
        left[2],
        room >> 1,
        k[256].wrapping_sub(room >> 1).wrapping_sub(room & 1),
        na,
        first.wrapping_sub(na << 16),
        n1.wrapping_sub(na),
        all.wrapping_sub(n1 << 20),
        slack.centred(),
    ]);
    for g in 0..ranges.len() {
        off |= spell(values[g], &ranges[g], &mut w);
    }
    for j in 0..4 {
        off |= (pre.mu[j] + st.lambda[j] * pre.e - st.link[j]).to_u64();
    }
    (Witness { values: w, x }, off)
}
