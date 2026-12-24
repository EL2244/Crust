//! The integer weights of read-outs, and their dual values modulo a prime. The module readout says what they
//! do.
use crate::generator::{NONCE_SCALE, nonce_place};
use crate::kernel::{Tables, invm, mulm, power_of_generator, powm};
use crate::opening::{LIMBS, PRIMES};
use crate::plaintext::{P, P4, ROWS};

/// One weight for each of the 240 rows of an element of the main ring.
pub type Weights = [i64; ROWS];

/// pi^4, and its cofactor p^4 / pi^4, on the basis zeta, zeta^2, zeta^4 and zeta^3 of Z[zeta_5].
pub const PI_4: [i64; 4] = [-529_061, -806_786, -529_061, -806_786];
pub const COFACTOR_4: [i64; 4] = [-806_786, -529_061, -806_786, -529_061];
/// The value of the cofactor at each slot, and the value of delta there over theta, modulo p^4.
pub const COFACTOR_VALUE: u64 = 1_335_847;
pub const DELTA_OVER_THETA: u64 = 340_837_298_064;
/// The factor that the circuit leaves on the two nonce ciphertexts at the bottom level.
pub const NONCE_FACTOR: u64 = 117_630_092_161;

/// An element a + b theta of Z[theta]/(p^4), where theta^2 = 7.
type Element = [u64; 2];

/// The product in Z[theta]/(p^4). plaintext's Slot::mul, Slot::pow and inverse_p4 compute the same; these copies
/// are the form that translates to Lean, since plaintext stays outside the proof.
fn times(x: Element, y: Element) -> Element {
    let seven = mulm(7, mulm(x[1], y[1], P4), P4);
    [(mulm(x[0], y[0], P4) + seven) % P4, (mulm(x[0], y[1], P4) + mulm(x[1], y[0], P4)) % P4]
}

fn power(x: Element, e: u128) -> Element {
    let mut y = [1, 0];
    for i in 0..128u32 {
        y = times(y, y);
        if e >> (127 - i) & 1 == 1 {
            y = times(y, x);
        }
    }
    y
}

/// The powers of a root of unity of order 385. The element 7 + theta generates the units modulo p, whose
/// order is 3 * 512 * 385, and its power p^6 is the root of unity modulo p^4 above it.
pub fn roots() -> Vec<Element> {
    let p3 = (P * P * P) as u128;
    let (root, mut out) = (power([7, 1], 3 * 512 * p3 * p3), Vec::with_capacity(385));
    let mut x = [1, 0];
    for _ in 0..385usize {
        out.push(x);
        x = times(x, root);
    }
    out
}

/// The inverse of a unit modulo p^4, whose group of units has the order 768 p^3.
pub fn inverse(a: u64) -> u64 {
    powm(a, (P - 1) * P * P * P - 1, P4)
}

/// The value of basis element r of the odd part at the slot row with coset z and place q.
fn basis_value(roots: &[Element], z: usize, q: usize, r: usize) -> Element {
    let zeta5 = 77 * power_of_generator(5, 1 + 2 * (q / 10) + r / 60);
    let zeta7 = 55 * power_of_generator(7, 2 * z + r / 10 % 6);
    let zeta11 = 35 * power_of_generator(11, q % 10 + r % 10);
    roots[(zeta5 + zeta7 + zeta11) % 385]
}

/// The coordinates of t zeta^(2^a). The power 0 of zeta is minus the sum of the basis.
fn times_basis(t: &[i64; 4], a: usize) -> [i64; 4] {
    const LOG: [usize; 5] = [0, 0, 1, 3, 2];
    let (mut out, mut constant) = ([0; 4], 0);
    for i in 0..4 {
        let e = (power_of_generator(5, i) + power_of_generator(5, a)) % 5;
        if e == 0 {
            constant = t[i];
        } else {
            out[LOG[e]] = t[i];
        }
    }
    [out[0] - constant, out[1] - constant, out[2] - constant, out[3] - constant]
}

/// The weights x, which read the coordinates of an element, moved to the weights that read t times that
/// element.
fn transposed(t: &[i64; 4], x: &[i64; 4]) -> [i64; 4] {
    let mut out = [0; 4];
    for a in 0..4 {
        let c = times_basis(t, a);
        out[a] = x[0] * c[0] + x[1] * c[1] + x[2] * c[2] + x[3] * c[3];
    }
    out
}

/// The integer nearest to y / p^4, for y of size below 2^23 p^4.
fn nearest(y: i64) -> i64 {
    const SHIFT: i128 = 1 << 23;
    let positive = (2 * (y as i128 + SHIFT * P4 as i128) + P4 as i128) as u128;
    (positive / (2 * P4 as u128)) as i64 - SHIFT as i64
}

/// Four weights along zeta_5, reduced modulo pi^4 from values below p^4 to sizes below 2^20.
fn short(x: [i64; 4]) -> [i64; 4] {
    let y = transposed(&COFACTOR_4, &x);
    let near = transposed(&PI_4, &[nearest(y[0]), nearest(y[1]), nearest(y[2]), nearest(y[3])]);
    [x[0] - near[0], x[1] - near[1], x[2] - near[2], x[3] - near[3]]
}

fn shorten(w: &mut Weights) {
    for t in 0..ROWS / 4 {
        let x = short([w[t], w[60 + t], w[120 + t], w[180 + t]]);
        w[t] = x[0];
        w[60 + t] = x[1];
        w[120 + t] = x[2];
        w[180 + t] = x[3];
    }
}

/// The sum over these places of coset z of one coordinate of the value of basis element r.
fn basis_sum(roots: &[Element], z: usize, places: &[usize], coordinate: usize, r: usize) -> u64 {
    let mut sum = 0;
    for i in 0..places.len() {
        sum = (sum + basis_value(roots, z, places[i], r)[coordinate]) % P4;
    }
    sum
}

/// The weights that read scale times the sum, over these places of coset z, of one coordinate of the slots,
/// from a ciphertext with this factor. The second coordinate is read in units of delta.
pub fn weights(
    roots: &[Element],
    z: usize,
    places: &[usize],
    coordinate: usize,
    scale: u64,
    factor: u64,
) -> Weights {
    let mut q = 1;
    for i in 0..LIMBS {
        q = mulm(q, PRIMES[i], P4);
    }
    let unit = if coordinate == 0 { 1 } else { DELTA_OVER_THETA };
    let over = mulm(mulm(COFACTOR_VALUE, factor, P4), unit, P4);
    let (k, mut w) = (mulm(mulm(P4 - q, scale, P4), inverse(over), P4), [0; ROWS]);
    for r in 0..ROWS {
        w[r] = mulm(basis_sum(roots, z, places, coordinate, r), k, P4) as i64;
    }
    shorten(&mut w);
    w
}

/// The weights of polynomial j of the nonce of attempt k, times its scale.
pub fn nonce_weights(roots: &[Element], k: usize, j: usize) -> Weights {
    let (at, scale) = (nonce_place(k, j), NONCE_SCALE[if j < 5 { 0 } else { 1 }]);
    weights(roots, 0, &[at.place], at.coordinate, scale, NONCE_FACTOR)
}

/// The matrix that takes values at the primitive roots of order r to coefficients on the basis of these
/// roots, for the root w modulo p.
pub fn inverse_matrix(r: usize, w: u64, p: u64) -> Vec<u64> {
    let (d, over, mut out) = (r - 1, invm(r as u64, p), Vec::new());
    for k in 0..d * d {
        let e = power_of_generator(r, k / d + k % d);
        out.push(mulm(powm(w, (r - e) as u64, p) + p - 1, over, p));
    }
    out
}

/// The three matrices of the inverse transform of the odd part modulo p.
pub fn inverse_matrices(p: u64) -> [Vec<u64>; 3] {
    let omega = Tables::new(&[5, 7, 11], p).omega;
    [inverse_matrix(5, omega[0], p), inverse_matrix(7, omega[1], p), inverse_matrix(11, omega[2], p)]
}

/// Entry i of the image of x under a matrix with d rows on the axis whose entries lie stride places apart.
fn axis_entry(x: &[u64], matrix: &[u64], d: usize, stride: usize, i: usize, p: u64) -> u64 {
    let (row, mut sum) = (i / stride % d, 0);
    for k in 0..d {
        sum = (sum + mulm(matrix[row * d + k], x[i - row * stride + k * stride], p)) % p;
    }
    sum
}

fn axis(x: &[u64], matrix: &[u64], d: usize, stride: usize, p: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(ROWS);
    for i in 0..ROWS {
        out.push(axis_entry(x, matrix, d, stride, i, p));
    }
    out
}

/// The values modulo p of the dual element on the 240 rows of slots. Coefficients are the image of slots
/// under the inverse transform of the odd part, whose matrix is symmetric. So these values are the image of
/// the weights, which must be of size below p.
pub fn dual_values(matrices: &[Vec<u64>; 3], w: &Weights, p: u64) -> Vec<u64> {
    let mut x = Vec::with_capacity(ROWS);
    for r in 0..ROWS {
        x.push((w[r] + p as i64) as u64 % p);
    }
    let x = axis(&x, &matrices[0], 4, 60, p);
    let x = axis(&x, &matrices[1], 6, 10, p);
    axis(&x, &matrices[2], 10, 1, p)
}
