//! What an adversary computes from values that it has seen.
use mldsa::ring::{Matrix, add, add_assign, centre, from_signed, intt, mul, multiply, ntt, sub};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_mask};
use mldsa::{Poly, PublicKey, Q, Set, hash};

const SET: Set = Set::MlDsa65;

/// The inverse of a value, and 0 for 0.
pub fn inverse(a: u32) -> u32 {
    crate::field::inverse(a)
}

/// Element i of a flat vector.
pub fn element(v: &[u32], i: usize) -> Poly {
    v[256 * i..256 * (i + 1)].try_into().unwrap()
}

/// The flat vector v / (k d), element by element, for the transform of d.
pub fn divide(v: &[u32], transform: &Poly, k: u32) -> Vec<u32> {
    let scale = transform.map(|x| inverse(mul(k, x)));
    let mut out = Vec::new();
    for i in 0..v.len() / 256 {
        let mut p = element(v, i);
        ntt(&mut p);
        (0..256).for_each(|j| p[j] = mul(p[j], scale[j]));
        intt(&mut p);
        out.extend(p);
    }
    out
}

/// a - b, value by value.
pub fn minus(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(&x, &y)| sub(x, y)).collect()
}

/// s1 from psi = xi + 8 c s1 and a known xi. c is given by its transform.
pub fn key_from_nonce(psi: &[u32], xi: &[u32], c: &Poly) -> Vec<u32> {
    divide(&minus(&psi[..1280], &xi[..1280]), c, 8)
}

/// s1 from two responses on one nonce.
pub fn key_from_two(psi: &[u32], c: &Poly, other: &[u32], c2: &Poly) -> Vec<u32> {
    divide(&minus(&psi[..1280], &other[..1280]), &element(&minus(c, c2), 0), 8)
}

/// s1 from s2, by A s1 = t - s2 in each coordinate of the transform.
pub fn key_from_low(a: &Matrix, t: &[u32], s2: &[u32]) -> Vec<u32> {
    let mut right: Vec<_> = (0..6).map(|i| element(&minus(t, s2), i)).collect();
    right.iter_mut().for_each(ntt);
    let mut s1 = [[0; 256]; 5];
    for j in 0..256 {
        let row = |r: usize| (0..5).map(|s| a.rows[r][s][j]).chain([right[r][j]]).collect();
        let mut rows: Vec<Vec<u32>> = (0..6).map(row).collect();
        eliminate(&mut rows, 5).into_iter().enumerate().for_each(|(r, s)| s1[s][j] = rows[r][5]);
    }
    s1.iter_mut().for_each(intt);
    s1.as_flattened().to_vec()
}

/// s1 from psi and a test on each coefficient of xi. Of the 393 values that psi leaves one passes, and by chance a
/// second can. So up to 64 choices in all are tried, and the first that gives a short vector is taken.
pub fn key_by_test(psi: &[u32], c: &Poly, fits: impl Fn(usize, u32) -> bool) -> Option<Vec<u32>> {
    let (mut found, mut choices) = (Vec::new(), 1);
    for j in 0..1280 {
        let left = (-196..=196).map(|d| sub(psi[j], from_signed(8 * d)));
        found.push(left.filter(|&value| fits(j, value)).collect::<Vec<_>>());
        choices *= found[j].len();
        (1..=64).contains(&choices).then_some(())?;
    }
    let key = |mut choice: usize| {
        let mut pick = |values: &Vec<u32>| {
            let place = choice % values.len();
            choice /= values.len();
            values[place]
        };
        key_from_nonce(psi, &found.iter().map(&mut pick).collect::<Vec<_>>(), c)
    };
    (0..choices).map(key).find(|s1| s1.iter().all(|&v| centre(v).abs() <= 4))
}

/// Brings rows modulo q to reduced echelon form on the first columns, and gives the columns of the pivots.
pub fn eliminate(rows: &mut [Vec<u32>], columns: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    for column in 0..columns {
        let used = pivots.len();
        let Some(found) = (used..rows.len()).find(|&i| rows[i][column] != 0) else { continue };
        rows.swap(used, found);
        let scale = inverse(rows[used][column]);
        let pivot: Vec<_> = rows[used].iter().map(|&x| mul(x, scale)).collect();
        for row in rows.iter_mut() {
            let factor = Q - row[column];
            if factor != Q {
                (column..pivot.len()).for_each(|k| row[k] = add(row[k], mul(factor, pivot[k])));
            }
        }
        rows[used] = pivot;
        pivots.push(column);
    }
    pivots
}

/// The flat vector y of five elements with M y = v, for six rows of transforms M, if the six rows agree on one.
pub fn solve_rows(rows: &[[Poly; 5]; 6], v: &[u32]) -> Option<Vec<u32>> {
    let mut right: Vec<Poly> = (0..6).map(|r| element(v, r)).collect();
    right.iter_mut().for_each(ntt);
    let mut y = [[0; 256]; 5];
    for j in 0..256 {
        let mut system: Vec<Vec<u32>> =
            (0..6).map(|r| rows[r].iter().map(|entry| entry[j]).chain([right[r][j]]).collect()).collect();
        (eliminate(&mut system, 5).len() == 5 && system[5][5] == 0).then_some(())?;
        (0..5).for_each(|s| y[s][j] = system[s][5]);
    }
    y.iter_mut().for_each(intt);
    Some(y.concat())
}

/// Weights w such that the sum of w_i times form i is the target, if the forms span it.
pub fn express(forms: &[Vec<u32>], target: &[u32]) -> Option<Vec<u32>> {
    let column = |k: usize| forms.iter().map(|form| form[k]).chain([target[k]]).collect();
    let mut rows: Vec<Vec<u32>> = (0..target.len()).map(column).collect();
    let pivots = eliminate(&mut rows, forms.len());
    rows[pivots.len()..].iter().all(|row| row[forms.len()] == 0).then_some(())?;
    let mut out = vec![0; forms.len()];
    pivots.iter().enumerate().for_each(|(r, &k)| out[k] = rows[r][forms.len()]);
    Some(out)
}

/// The choices of signs for these values under which each relation holds. A relation has weights and then its right
/// side. Bit i of a choice is set if value i keeps its sign.
pub fn signs(values: &[u32], relations: &[Vec<u32>]) -> Vec<u32> {
    let holds = |choice: u32, relation: &Vec<u32>| {
        let term =
            |i: usize| mul(relation[i], if choice >> i & 1 == 1 { values[i] } else { sub(0, values[i]) });
        (0..values.len()).map(term).fold(0, add) == relation[values.len()]
    };
    (0..1 << values.len())
        .filter(|&choice| relations.iter().all(|relation| holds(choice, relation)))
        .collect()
}

/// Signs from s1 and the public key alone, with hints made from public values. None unless s1 is short.
pub fn forge(pk: &[u8], message: &[u8], s1: &[u32]) -> Option<Vec<u8>> {
    (s1.len() == 1280 && s1.iter().all(|&v| centre(v).abs() <= 4)).then_some(())?;
    let key = PublicKey::expand(SET, pk)?;
    let mu = hash::mu(&key.tr, b"", message)?;
    for attempt in 0..300 {
        let (mut z, mut w, mut sig) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; SET.sig_len()]);
        expand_mask(SET, &harness::seed::fixed("attacks-gyre/forge", attempt), 0, &mut z);
        z.as_flattened_mut().iter_mut().for_each(|v| *v = from_signed(centre(*v) / 2));
        key.a.times(&z, &mut w);
        let w1 = w.map(|p| high_bits(SET, &p));
        let c_tilde = hash::commitment_hash(SET, &mu, &w1);
        let c = challenge(SET, &c_tilde);
        (0..5).for_each(|i| add_assign(&mut z[i], &multiply(&c, &element(s1, i))));
        if key.assemble(&c_tilde, &z, &w1, &mut sig) {
            return Some(sig);
        }
    }
    None
}
