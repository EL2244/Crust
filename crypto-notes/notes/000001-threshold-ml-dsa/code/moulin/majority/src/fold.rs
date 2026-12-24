//! The two folds that shrink a claim <x, y> = z to one product. Each fold reads x and y as values of polynomials X and
//! Y with vector coefficients, opens H = <X, Y> at enough points under masks, and evaluates all three at a fresh coin.
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;

use crate::extension::{Ext, K};
use crate::relations::{Claim, Reader};
use crate::suite::D;

/// The count of pieces k1 and their length k2: k1 is the power of 2 that makes k1 + k2 least, the lesser on a tie.
pub fn pieces(products: usize) -> [usize; 2] {
    let mut k1 = 1;
    for log in 1..17usize {
        let next = 1 << log;
        if next + products.div_ceil(next) < k1 + products.div_ceil(k1) {
            k1 = next;
        }
    }
    [k1, products.div_ceil(k1)]
}

/// The Lagrange weights at r. Each point comes with the inverse of the product of its differences from the others, and
/// no step divides by a difference from r.
fn weights_at(r: K, points: &[[Fp; 2]]) -> Vec<K> {
    let (mut product, mut weights) = (K::ONE, Vec::with_capacity(points.len()));
    for i in 0..points.len() {
        weights.push(product);
        product = product * (r - K::of(points[i][0]));
    }
    product = K::ONE;
    for back in 0..points.len() {
        let i = points.len() - 1 - back;
        weights[i] = (weights[i] * product).scale(points[i][1]);
        product = product * (r - K::of(points[i][0]));
    }
    weights
}

/// The powers of the root w of order 2 k1.
fn roots(k1: usize) -> Vec<Fp> {
    let (w, mut power, mut roots) = (Fp::from_i64(7).pow((P - 1) / (2 * k1 as u64)), Fp::ONE, Vec::new());
    for _ in 0..2 * k1 {
        roots.push(power);
        power = power * w;
    }
    roots
}

/// The even powers of w, which carry X and Y, and these with all odd powers but the last, which carry H.
fn roots_as_points(k1: usize) -> (Vec<[Fp; 2]>, Vec<[Fp; 2]>) {
    let (roots, once, twice) = (roots(k1), Fp::from_i64(k1 as i64).inv(), Fp::from_i64(2 * k1 as i64).inv());
    let (mut pieces, mut all, last) = (Vec::new(), Vec::new(), roots[2 * k1 - 1]);
    for j in 0..k1 {
        pieces.push([roots[2 * j], roots[2 * j] * once]);
    }
    for j in 0..2 * k1 - 1 {
        let a = if j < k1 { roots[2 * j] } else { roots[2 * (j - k1) + 1] };
        all.push([a, a * (a - last) * twice]);
    }
    (pieces, all)
}

/// 0! to n!, and their inverses.
fn factorials(n: usize) -> (Vec<Fp>, Vec<Fp>) {
    let mut up = vec![Fp::ONE; n + 1];
    for i in 0..n {
        up[i + 1] = up[i] * Fp::from_i64(i as i64 + 1);
    }
    let mut down = vec![up[n].inv(); n + 1];
    for back in 0..n {
        down[n - back - 1] = down[n - back] * Fp::from_i64((n - back) as i64);
    }
    (up, down)
}

/// The points 0 to n.
fn integers_as_points(n: usize) -> Vec<[Fp; 2]> {
    let ((_, down), mut points) = (factorials(n), Vec::with_capacity(n + 1));
    for a in 0..n + 1 {
        let both = down[a] * down[n - a];
        points.push([Fp::from_i64(a as i64), if (n - a) % 2 == 1 { -both } else { both }]);
    }
    points
}

/// The entries of x and y that one pass takes side by side, and the values in a row: D for each x, then one for each y.
const COLUMNS: usize = 8;
const ROW: usize = (D + 1) * COLUMNS;

/// A public factor w with floor(2^64 w/P), by which a word is multiplied mod P with no division.
fn factor(w: Fp) -> [u64; 2] {
    [w.value(), (((w.value() as u128) << 64) / P as u128) as u64]
}

/// A word below 2P that is a w mod P, for any word a.
#[inline(always)]
fn times(a: u64, w: [u64; 2]) -> u64 {
    let estimate = ((a as u128 * w[1] as u128) >> 64) as u64;
    a.wrapping_mul(w[0]).wrapping_sub(estimate.wrapping_mul(P))
}

/// Rows a and b become a + root b and a - root b. Entries are words that grow by at most 2P.
fn butterfly(rows: &mut [u64], a: usize, b: usize, root: [u64; 2]) {
    let (low, high) = rows.split_at_mut(ROW * b);
    let (low, high) = (&mut low[ROW * a..ROW * (a + 1)], &mut high[..ROW]);
    for c in 0..ROW {
        let (x, t) = (low[c], times(high[c], root));
        low[c] = x.wrapping_add(t);
        high[c] = x.wrapping_add(2 * P).wrapping_sub(t);
    }
}

/// Takes the count rows from first on, which hold values at even powers of w, to the values at odd powers: down to the
/// coefficients, times w^i / k1, and back. The exponent turned belongs to this block of the transform. The table holds
/// the 2 k1 powers of w, and then the first k1 of them over k1. At most 16 layers leave entries below 34 P.
fn extend(rows: &mut [u64], first: usize, count: usize, turned: usize, table: &[[u64; 2]]) {
    let (k1, half) = (table.len() / 3, count / 2);
    if count == 1 {
        for c in ROW * first..ROW * (first + 1) {
            rows[c] = times(rows[c], table[2 * k1 + turned]);
        }
        return;
    }
    for j in 0..half {
        butterfly(rows, first + j, first + half + j, table[(2 * k1 - turned) % (2 * k1)]);
    }
    extend(rows, first, half, turned / 2, table);
    extend(rows, first + half, half, turned / 2 + k1 / 2, table);
    for j in 0..half {
        butterfly(rows, first + j, first + half + j, table[j * (k1 / half)]);
    }
}

fn table(k1: usize) -> Vec<[u64; 2]> {
    let (roots, once, mut table) = (roots(k1), Fp::from_i64(k1 as i64).inv(), Vec::with_capacity(3 * k1));
    for i in 0..3 * k1 {
        table.push(factor(if i < 2 * k1 { roots[i] } else { roots[i - 2 * k1] * once }));
    }
    table
}

/// The element with these sums as coefficients, each below 2^120.
fn reduced(sums: &[u128]) -> K {
    let mut values = [Fp::ZERO; D];
    for c in 0..D {
        values[c] = Fp::reduce_sum(sums[c]);
    }
    Ext(values)
}

/// Adds x times y to the sums.
#[inline(always)]
fn add_scaled(sums: &mut [u128], x: K, y: Fp) {
    for c in 0..D {
        sums[c] = sums[c].wrapping_add(x.0[c].times(y));
    }
}

/// The sum of x_i y_i, with one reduction at its end.
fn scaled_sum(x: &[K], y: &[Fp]) -> K {
    let mut sums = [0u128; D];
    for i in 0..x.len() {
        add_scaled(&mut sums, x[i], y[i]);
    }
    reduced(&sums)
}

/// Fills a row with the next count entries of a piece, and with zeros past them.
fn gather(row: &mut [u64], claim: &Claim, at: &mut Reader, step: &[[Fp; D]; D], count: usize) {
    for i in 0..COLUMNS {
        let (weight, x, y) = if i < count { claim.read(at, step) } else { (K::ZERO, Fp::ZERO, Fp::ZERO) };
        for c in 0..D {
            row[D * i + c] = (weight.0[c] * x).value();
        }
        row[D * COLUMNS + i] = y.value();
    }
}

/// Adds the products of the columns of each row to the sums of that row.
fn add_rows(sums: &mut [u128], rows: &[u64]) {
    for j in 0..rows.len() / ROW {
        let (sums, row) = (&mut sums[D * j..D * (j + 1)], &rows[ROW * j..ROW * (j + 1)]);
        for n in 0..D * COLUMNS {
            sums[n % D] = sums[n % D].wrapping_add(row[n] as u128 * row[D * COLUMNS + n / D] as u128);
        }
    }
}

/// First fold: H at all points but the first, for k1 pieces of length k2.
pub fn first_products([k1, k2]: [usize; 2], claim: &Claim) -> Secret<Vec<K>> {
    let (table, step, mut readers) = (table(k1), claim.step(), claim.readers(0, k2, &vec![K::ONE; k1]));
    let (mut rows, mut sums) = (Secret::new(vec![0; ROW * k1]), Secret::new(vec![0; 2 * D * k1]));
    for pass in 0..k2.div_ceil(COLUMNS) {
        for j in 0..k1 {
            gather(&mut rows[ROW * j..ROW * (j + 1)], claim, &mut readers[j], &step, k2 - COLUMNS * pass);
        }
        add_rows(&mut sums[..D * k1], &rows);
        extend(&mut rows, 0, k1, 0, &table);
        add_rows(&mut sums[D * k1..], &rows);
    }
    let mut h = Secret::new(Vec::with_capacity(2 * k1 - 2));
    for e in 1..2 * k1 - 1 {
        h.push(reduced(&sums[D * e..]));
    }
    h
}

/// The sum of the products of two lists, place by place.
fn inner(a: &[K], b: &[K]) -> K {
    let mut sum = K::ZERO;
    for i in 0..a.len() {
        sum = sum + a[i] * b[i];
    }
    sum
}

/// z less the sum of h.
fn less(z: K, h: &[K]) -> K {
    let mut left = z;
    for i in 0..h.len() {
        left = left - h[i];
    }
    left
}

/// First fold: the weight of each piece at r.
pub fn first_weights(k1: usize, r: K) -> Vec<K> {
    weights_at(r, &roots_as_points(k1).0)
}

/// First fold: X(r) and Y(r), each after its element of a random pair that hides the last opening.
pub fn first_fold([k1, k2]: [usize; 2], r: K, claim: &Claim, pair: [K; 2]) -> [Secret<Vec<K>>; 2] {
    let (weights, step, mut sums) = (first_weights(k1, r), claim.step(), Secret::new(vec![0; 2 * D * k2]));
    let mut readers = claim.readers(0, k2, &weights);
    for j in 0..claim.entries().div_ceil(k2) {
        for i in 0..k2 {
            let (weight, x, y) = claim.read(&mut readers[j], &step);
            add_scaled(&mut sums[2 * D * i..], weight, x);
            add_scaled(&mut sums[2 * D * i + D..], weights[j], y);
        }
    }
    let (mut xs, mut ys) = (Secret::new(vec![pair[0]; k2 + 1]), Secret::new(vec![pair[1]; k2 + 1]));
    for i in 0..k2 {
        (xs[i + 1], ys[i + 1]) = (reduced(&sums[2 * D * i..]), reduced(&sums[2 * D * i + D..]));
    }
    [xs, ys]
}

/// First fold: H(r), where h holds H at all points but the first, and the claim z fixes that one.
pub fn first_value(k1: usize, r: K, z: K, h: &[K]) -> K {
    let weights = weights_at(r, &roots_as_points(k1).1);
    weights[0] * less(z, &h[..k1 - 1]) + inner(&weights[1..], h)
}

/// Second fold: H = X Y at 0 and at 2 to 2 k2, from X and Y at 0 to k2. At a point e past k2 the Lagrange weight of j
/// is e!/(e - k2 - 1)! over e - j, times a factor of j alone.
pub fn second_products(x: &[K], y: &[K]) -> Secret<Vec<K>> {
    let (k2, points) = (x.len() - 1, integers_as_points(x.len() - 1));
    let ((up, down), mut inverses) = (factorials(2 * k2), Vec::with_capacity(2 * k2));
    for back in 0..2 * k2 {
        inverses.push(up[2 * k2 - back - 1] * down[2 * k2 - back]);
    }
    let (mut xs, mut ys, mut h) = (Secret::new(Vec::new()), Secret::new(Vec::new()), Secret::new(Vec::new()));
    for j in 0..k2 + 1 {
        xs.push(x[j].scale(points[j][1]));
        ys.push(y[j].scale(points[j][1]));
        if j != 1 {
            h.push(x[j] * y[j]);
        }
    }
    for e in k2 + 1..2 * k2 + 1 {
        let (whole, inverses) = (up[e] * down[e - k2 - 1], &inverses[2 * k2 - e..3 * k2 + 1 - e]);
        h.push(scaled_sum(&xs, inverses).scale(whole) * scaled_sum(&ys, inverses).scale(whole));
    }
    h
}

/// Second fold: X(r) or Y(r).
pub fn second_fold(r: K, x: &[K]) -> K {
    inner(&weights_at(r, &integers_as_points(x.len() - 1)), x)
}

/// Second fold: H(r), where h holds H at 0 and at 2 to 2 k2, and the claim z fixes H(1).
pub fn second_value(r: K, z: K, h: &[K]) -> K {
    let weights = weights_at(r, &integers_as_points(h.len()));
    weights[0] * h[0] + weights[1] * less(z, &h[1..h.len() / 2]) + inner(&weights[2..], &h[1..])
}

/// Whether r is none of the points 1 to k2, at which the random pair would lose its weight.
pub fn misses(r: K, k2: usize) -> bool {
    let mut apart = true;
    for e in 1..k2 + 1 {
        apart &= r != K::of(Fp::from_i64(e as i64));
    }
    apart
}
