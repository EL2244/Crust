//! Vectors over R_q as flat lists of values below q, 256 to a polynomial, and the algebra that the plays share.
use mldsa::encode::pk_decode;
use mldsa::ring::{add, centre, intt, mul, multiply, ntt, sub};
use mldsa::{MAX_K, Matrix, Poly, Q, Set};

/// The parameter set.
pub const SET: Set = Set::MlDsa65;

/// Polynomial p of a flat vector.
pub fn poly(v: &[u32], p: usize) -> Poly {
    std::array::from_fn(|j| v[256 * p + j])
}

/// The polynomials of a flat vector.
pub fn polys(v: &[u32]) -> Vec<Poly> {
    (0..v.len() / 256).map(|p| poly(v, p)).collect()
}

/// a + b.
pub fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| add(x, y)).collect()
}

/// a - b.
pub fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| sub(x, y)).collect()
}

/// k v for a number k below q.
pub fn scaled(v: &[u32], k: u32) -> Vec<u32> {
    v.iter().map(|&x| mul(x, k)).collect()
}

/// c v, polynomial by polynomial.
pub fn times(c: &Poly, v: &[u32]) -> Vec<u32> {
    polys(v).iter().flat_map(|p| multiply(c, p)).collect()
}

/// The centred values.
pub fn centred(v: &[u32]) -> Vec<i32> {
    v.iter().map(|&x| centre(x)).collect()
}

/// The inverse of a number modulo q, or 0 for 0.
pub fn inverse_number(x: u32) -> u32 {
    let (mut base, mut e, mut r) = (x, Q - 2, 1);
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, base);
        }
        (base, e) = (mul(base, base), e >> 1);
    }
    r
}

/// The inverse in R_q, if there is one.
pub fn inverse(d: &Poly) -> Option<Poly> {
    let mut x = *d;
    ntt(&mut x);
    if x.contains(&0) {
        return None;
    }
    x = x.map(inverse_number);
    intt(&mut x);
    Some(x)
}

/// The s with r - r' = k (c - c') s, from two responses r = x + k c s and r' = x + k c' s on one x.
pub fn quotient(r: &[u32], r2: &[u32], k: u32, c: &Poly, c2: &Poly) -> Option<Vec<u32>> {
    let d = poly(&scaled(&minus(c, c2), k), 0);
    Some(times(&inverse(&d)?, &minus(r, r2)))
}

/// A v for a vector of five polynomials.
pub fn matrix_times(a: &Matrix, v: &[u32]) -> Vec<u32> {
    let mut out = [[0; 256]; 6];
    a.times(&polys(v), &mut out);
    out.as_flattened().to_vec()
}

/// The whole t = 2^13 t1 + t0.
pub fn whole_t(pk: &[u8], t0: &[u32]) -> Vec<u32> {
    let mut t1 = [[0; 256]; MAX_K];
    pk_decode(SET, pk, &mut t1);
    plus(&scaled(&t1.as_flattened()[..1536], 1 << 13), t0)
}

/// The x with (A x) = y on five named rows of A, solved at each point of the transform. y holds all six rows.
pub fn solve_rows(a: &Matrix, y: &[u32], rows: [usize; 5]) -> Option<Vec<u32>> {
    let mut hat = polys(y);
    hat.iter_mut().for_each(ntt);
    let mut x = [[0; 256]; 5];
    for j in 0..256 {
        let mut m: Vec<Vec<u32>> =
            rows.iter().map(|&r| (0..5).map(|s| a.rows[r][s][j]).chain([hat[r][j]]).collect()).collect();
        let solution = solve(&mut m, 5)?;
        for s in 0..5 {
            x[s][j] = solution[s];
        }
    }
    x.iter_mut().for_each(intt);
    Some(x.as_flattened().to_vec())
}

/// The short s1 with A s1 = t - s2 on five of the six rows, from a candidate for s2 with at most one false polynomial.
pub fn s1_from_s2(a: &Matrix, t: &[u32], s2: &[u32]) -> Option<Vec<u32>> {
    let y = minus(t, s2);
    let without = |r: usize| solve_rows(a, &y, std::array::from_fn(|i| i + usize::from(i >= r)));
    (0..6).filter_map(without).find(|s1| centred(s1).iter().all(|x| x.abs() <= 4))
}

/// The solution modulo q of a system of n unknowns, given as rows of n coefficients and a right side. None if the
/// rows do not fix it or contradict each other.
pub fn solve(m: &mut [Vec<u32>], n: usize) -> Option<Vec<u32>> {
    for col in 0..n {
        let pivot = (col..m.len()).find(|&r| m[r][col] != 0)?;
        m.swap(col, pivot);
        let row = scaled(&m[col], inverse_number(m[col][col]));
        for r in 0..m.len() {
            let k = m[r][col];
            if r != col && k != 0 {
                for i in col..=n {
                    m[r][i] = sub(m[r][i], mul(k, row[i]));
                }
            }
        }
        m[col] = row;
    }
    m[n..].iter().all(|r| r[n] == 0).then(|| (0..n).map(|r| m[r][n]).collect())
}

/// pack(v, bits) of the specification.
pub fn pack(v: &[u32], bits: usize) -> Vec<u8> {
    let (mut out, mut held, mut count) = (Vec::new(), 0u64, 0);
    for &x in v {
        (held, count) = (held | u64::from(x & ((1 << bits) - 1)) << count, count + bits);
        while count >= 8 {
            out.push(held as u8);
            (held, count) = (held >> 8, count - 8);
        }
    }
    out.extend((count > 0).then_some(held as u8));
    out
}

/// The first count values of packed bytes.
pub fn unpack(bytes: &[u8], count: usize, bits: usize) -> Vec<u32> {
    let one = |i: usize| {
        let (from, to) = (i * bits / 8, ((i + 1) * bits).div_ceil(8));
        let held = bytes[from..to].iter().rev().fold(0u64, |held, &b| held << 8 | u64::from(b));
        (held >> (i * bits % 8)) as u32 & ((1 << bits) - 1)
    };
    (0..count).map(one).collect()
}
