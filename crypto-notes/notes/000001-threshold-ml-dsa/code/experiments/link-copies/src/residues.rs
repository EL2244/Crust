//! Linear systems modulo q, and the test of a recovered key.
use mldsa::Set::MlDsa65;
use mldsa::{Matrix, Poly, Q, ring};
use seed_engine::fq::inverse;

/// Pivots that are cleared together.
const PANEL: usize = 16;

/// Takes from a row, from column c on, its multiples of the pivots of the columns from c on.
fn clear(row: &mut [u32], pivots: &[Vec<u32>], c: usize, sums: &mut [u64]) {
    let by: Vec<u64> = (0..pivots.len()).map(|k| (Q - row[c + k]) as u64).collect();
    sums[c..].iter_mut().zip(&row[c..]).for_each(|(s, x)| *s = *x as u64);
    for (g, pivot) in by.iter().zip(pivots) {
        sums[c..].iter_mut().zip(&pivot[c..]).for_each(|(s, x)| *s += g * *x as u64);
    }
    row[c..].iter_mut().zip(&sums[c..]).for_each(|(x, s)| *x = (s % Q as u64) as u32);
}

/// The one solution of a system whose rows end with their right sides. None if the rows do not fix it, or contradict
/// each other.
pub fn solve(mut m: Vec<Vec<u32>>) -> Option<Vec<u32>> {
    let n = m[0].len() - 1;
    let mut sums = vec![0; n + 1];
    for first in (0..n).step_by(PANEL) {
        let end = n.min(first + PANEL);
        for c in first..end {
            let r = (c..m.len()).find(|&r| {
                let (head, rest) = m.split_at_mut(r);
                clear(&mut rest[0], &head[first..c], first, &mut sums);
                rest[0][c] != 0
            })?;
            m.swap(c, r);
            let by = inverse(m[c][c]);
            m[c].iter_mut().for_each(|x| *x = ring::mul(*x, by));
            let (head, rest) = m.split_at_mut(c);
            head[first..].iter_mut().for_each(|row| clear(row, &rest[..1], c, &mut sums));
        }
        let (head, rest) = m.split_at_mut(end);
        rest.iter_mut().for_each(|row| clear(row, &head[first..], first, &mut sums));
    }
    if m[n..].iter().any(|row| row[n] != 0) {
        return None;
    }
    let mut x = vec![0; n];
    for r in (0..n).rev() {
        x[r] = (r + 1..n).fold(m[r][n], |s, c| ring::sub(s, ring::mul(m[r][c], x[c])));
    }
    Some(x)
}

/// The polynomials s with v = factor c s.
pub fn quotient(v: &[u32], factor: u32, c: &Poly) -> Vec<Poly> {
    let mut by = *c;
    ring::ntt(&mut by);
    let one = |x: &Poly| {
        let mut x = *x;
        ring::ntt(&mut x);
        ring::multiply_out(&x, &by.map(|y| inverse(ring::mul(y, factor))))
    };
    v.as_chunks().0.iter().map(one).collect()
}

/// The s_1 with A s_1 = t - s_2 on all six rows, if there is one.
pub fn first_half(a: &Matrix, t: &[Poly; 6], s2: &[Poly]) -> Option<Vec<Poly>> {
    let mut columns = [[[0; 256]; 6]; 6];
    for k in 0..5 {
        let mut unit = [[0; 256]; 5];
        unit[k][0] = 1;
        a.times(&unit, &mut columns[k]);
    }
    columns[5] = *t;
    (0..6).for_each(|i| ring::sub_assign(&mut columns[5][i], &s2[i]));
    columns.as_flattened_mut().iter_mut().for_each(ring::ntt);
    let mut out = vec![[0; 256]; 5];
    for s in 0..256 {
        let x = solve((0..6).map(|i| (0..6).map(|k| columns[k][i][s]).collect()).collect())?;
        (0..5).for_each(|k| out[k][s] = x[k]);
    }
    ring::vector_intt(&mut out, 5);
    Some(out)
}

/// Whether s_1, beside the public key and all of t, signs a message that nobody approved, for the stock verifiers.
pub fn forges(pk: &[u8], a: &Matrix, t: &[Poly; 6], s1: &[Poly]) -> bool {
    let (mut image, mut s2) = ([[0; 256]; 6], *t);
    a.times(s1, &mut image);
    (0..6).for_each(|i| ring::sub_assign(&mut s2[i], &image[i]));
    if s1.iter().chain(&s2).flatten().any(|&x| ring::centre(x).abs() > 4) {
        return false;
    }
    let (rho, tr, empty) = (pk[..32].try_into().unwrap(), mldsa::hash::tr(pk), [[0; 256]; 8]);
    let mut parts =
        mldsa::encode::SecretParts { rho, key: [1; 32], tr, s1: [[0; 256]; 7], s2: empty, t0: empty };
    parts.s1[..5].copy_from_slice(s1);
    parts.s2[..6].copy_from_slice(&s2);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&t[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", b"never approved", &[0; 32], &mut sig)
        && harness::stock::verifies(pk, b"", b"never approved", &sig)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_fix_the_solution_after_a_swap_and_not_if_one_is_missing_or_false() {
        let x: Vec<u32> = (0..40).map(|i| 1000 * i + 7).collect();
        let row = |r: u64| {
            let draw = |c| u32::from_le_bytes(harness::seed::fixed("m", 64 * r + c)) % Q;
            let mut v: Vec<u32> = (0..40).map(|c| if r == 3 && c < 20 { 0 } else { draw(c) }).collect();
            v.push(v.iter().zip(&x).fold(0, |s, y| ring::add(s, ring::mul(*y.0, *y.1))));
            v
        };
        let mut m: Vec<_> = (0..42).map(row).collect();
        assert_eq!(solve(m.clone()), Some(x.clone()));
        assert_eq!(solve(m[..39].to_vec()), None);
        m[41][40] ^= 1;
        assert_eq!(solve(m), None);
    }
}
