//! The weights of the packed check (section 5 of the packed form), in Kp, the extension of F_P of degree 8 by
//! a root Z of Z^8 - 7. Relation j weighs r^j σ^(s + 1) in slot s. In the check a party weighs its slots in
//! the first part by μ_i and its share of the second part by L_i. Ω_i (Υ_i in the packed form) carries the
//! mixed results into the first part. The coins, the points of parties and slots, and all that follows from
//! them are public, so loops may branch on them. `by_slots` also weighs a party's outputs, which are shares,
//! and it branches only on their lengths.
use crate::field::{Fp, Kp, Scalar};
use crate::hadamard::SYLVESTER;
use crate::shamir::lagrange;

/// 1/x, and 0 for 0. The product of x and its image under Z -> -Z lies in F_P(Z^2). The product of that with
/// its image under Z^2 -> -Z^2 lies in F_P(Z^4). The product of that with its image under Z^4 -> -Z^4 is the
/// norm of x, which lies in F_P.
pub fn inverse(x: Kp) -> Kp {
    let first = turned(x, 1);
    let even = x * first;
    let second = turned(even, 2);
    let fourth = even * second;
    let third = turned(fourth, 4);
    let norm = (fourth * third).0[0];
    (first * second * third).scale(norm.inv())
}

/// The element with the sign changed at each place c whose quotient c / step is odd. For an element in the
/// powers of Z^step, these are the odd multiples of step, and the result is the conjugate that takes Z^step
/// to -Z^step.
fn turned(x: Kp, step: usize) -> Kp {
    let mut out = x;
    for c in 0..8 {
        if c / step % 2 == 1 {
            out.0[c] = -x.0[c];
        }
    }
    out
}

/// x^e, by repeated squaring from the low bit of e up.
pub fn power(x: Kp, e: u64) -> Kp {
    let (mut out, mut square, mut rest) = (Kp::of(Fp::ONE), x, e);
    while rest > 0 {
        if rest & 1 == 1 {
            out = out * square;
        }
        square = square * square;
        rest >>= 1;
    }
    out
}

/// x^first to x^(first + count - 1), by a running product.
pub fn powers_from(x: Kp, first: u64, count: usize) -> Vec<Kp> {
    let (mut out, mut next) = (Vec::with_capacity(count), power(x, first));
    for _ in 0..count {
        out.push(next);
        next = next * x;
    }
    out
}

/// σ^(s + 1) for each of the k slots: the factor of slot s in the weight of each relation.
pub fn slot_factors(sigma: Kp, k: usize) -> Vec<Kp> {
    powers_from(sigma, 1, k)
}

/// The sum over slots s of `factors[s]` times `items[s]`, where `factors` holds σ^(s + 1).
pub fn over_slots(factors: &[Kp], items: &[Kp]) -> Kp {
    let mut total = Kp::zero();
    for s in 0..factors.len() {
        total = total + factors[s] * items[s];
    }
    total
}

/// The sum over relations j and slots s of r^(first + j) σ^(s + 1) times `values[k * j + s]`, where k is the
/// number of factors. This is what the target z adds for results that stand slot by slot. Values past the
/// last whole relation add nothing.
pub fn by_slots(r: Kp, first: u64, factors: &[Kp], values: &[Fp]) -> Kp {
    let k = factors.len();
    let claims = if k == 0 { 0 } else { values.len() / k };
    let (mut total, mut weight) = (Kp::zero(), power(r, first));
    for j in 0..claims {
        let mut claim = Kp::zero();
        for s in 0..k {
            claim = claim + factors[s].scale(values[k * j + s]);
        }
        total = total + weight * claim;
        weight = weight * r;
    }
    total
}

/// The Lagrange weight of the point `at` among these distinct points, at each slot, or 0 at each slot if `at`
/// is not one of them. The product over the other points of `at` minus each is the same at every slot, so one
/// inverse serves all.
pub fn at_slots(points: &[Fp], at: Fp, slots: &[Fp]) -> Vec<Fp> {
    let (mut below, mut participant) = (Fp::ONE, false);
    for b in 0..points.len() {
        if points[b] == at {
            participant = true;
        } else {
            below = below * (at - points[b]);
        }
    }
    let over = if participant { below.inv() } else { Fp::ZERO };
    let mut out = Vec::with_capacity(slots.len());
    for s in 0..slots.len() {
        let mut above = over;
        for b in 0..points.len() {
            if points[b] != at {
                above = above * (slots[s] - points[b]);
            }
        }
        out.push(above);
    }
    out
}

/// μ_i (L^ς_i in the packed form) for the party whose point is `at`: the sum over slots of σ^(s + 1) times
/// its Lagrange weight at slot s among the points of S. It is 0 for a point outside S.
pub fn mu(points: &[Fp], at: Fp, slots: &[Fp], factors: &[Kp]) -> Kp {
    let weights = at_slots(points, at, slots);
    let mut total = Kp::zero();
    for s in 0..factors.len() {
        total = total + factors[s].scale(weights[s]);
    }
    total
}

/// L_i for the party whose point is `at`: its Lagrange weight at 0 among `points`, and 0 if `at` is not among
/// them.
pub fn at_zero(points: &[Fp], at: Fp) -> Fp {
    at_slots(points, at, &[Fp::ZERO])[0]
}

/// One layer of the Sylvester transform: the sums and differences of entries that lie `len` apart.
fn layer(x: &mut [Kp], len: usize) {
    let mut start = 0;
    while start < SYLVESTER {
        for j in start..start + len {
            let (a, b) = (x[j], x[j + len]);
            x[j] = a + b;
            x[j + len] = a - b;
        }
        start += 2 * len;
    }
}

/// The Sylvester-Hadamard matrix of order `SYLVESTER` on the first 256 entries, in place. Entry (i, j) is -1
/// to the number of ones in i AND j. It is symmetric, and its square is 256 times the identity.
fn sylvester(x: &mut [Kp]) {
    let mut len = 1;
    while len < SYLVESTER {
        layer(x, len);
        len *= 2;
    }
}

/// Ω_i at the point `at`, for each i below c = ⌈256/k⌉, where k is the number of factors. This is Υ_i of the
/// packed form. Ω holds the inverse Sylvester matrix applied to r^i σ^(s + 1) at the first 256 places c s +
/// i, and r^i σ^(s + 1) itself at each spare place. Ω_i is the polynomial of degree below k whose value at
/// slot s is Ω at place c s + i divided by σ^(s + 1). σ must not be 0, which step 1 of the packed check
/// tests.
pub fn omega(r: Kp, factors: &[Kp], slots: &[Fp], at: Fp) -> Vec<Kp> {
    let k = factors.len();
    let c = SYLVESTER.div_ceil(k);
    let across = powers_from(r, 0, c);
    let mut held = Vec::with_capacity(c * k);
    for p in 0..c * k {
        held.push(across[p % c] * factors[p / c]);
    }
    sylvester(&mut held);
    let over = Fp::small(SYLVESTER as i64).inv();
    for p in 0..SYLVESTER {
        held[p] = held[p].scale(over);
    }
    let weights = lagrange(slots, at);
    let mut by_slot = Vec::with_capacity(k);
    for s in 0..k {
        by_slot.push(inverse(factors[s]).scale(weights[s]));
    }
    let mut out = Vec::with_capacity(c);
    for i in 0..c {
        let mut total = Kp::zero();
        for s in 0..k {
            total = total + held[c * s + i] * by_slot[s];
        }
        out.push(total);
    }
    out
}
