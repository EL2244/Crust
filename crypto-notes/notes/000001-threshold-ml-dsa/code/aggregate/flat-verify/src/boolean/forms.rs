//! The closed forms of the Boolean half (aggregate-inner-proof.md, section 8): the skip round, RR, Kr and wrow.
use super::fixed::*;
use super::kernels::correlate;
use crate::e::Acc;
use crate::e::E;
use crate::e::dot;
use crate::e::eq_at;
use crate::e::eq_table;
use alloc::vec::Vec;

/// The extension at p of the bit weights `X^b`, under which a word counts as its element of K.
pub fn word_weight(p: &[E]) -> E {
    let mut weight = E::ONE;
    for k in 0..p.len() {
        weight *= p[k].mul_k(1 ^ 1 << (1 << k)).plus_one()
    }
    weight
}
/// The value `sel~(p)`, the sum of eq(p, j) over j below s; it is 1 once s reaches `2^len`.
pub fn in_use(p: &[E], s: usize) -> E {
    if s >> p.len() != 0 {
        return E::ONE;
    }
    // After step k, this is the sum over the first k + 1 coordinates and the j below s mod 2^(k + 1).
    let mut sum = E::ZERO;
    for k in 0..p.len() {
        let set = p[k] * sum;
        sum = if s >> k & 1 == 1 { p[k].plus_one() + set } else { sum + set }
    }
    sum
}
/// The sum of the entries of x at the set bits of m.
pub(super) fn subset(x: &[E], m: u64) -> E {
    let mut sum = E::ZERO;
    for b in 0..64 {
        if m >> b & 1 == 1 {
            sum += x[b]
        }
    }
    sum
}
/// The sum of the products of x with elements of K, over the entries of k.
fn dot_k(x: &[E], k: &[u64]) -> E {
    let mut sum = Acc::default();
    for i in 0..k.len() {
        sum.add_prod_k(x[i], k[i])
    }
    sum.reduce()
}
/// The sum over y below 16 of `x[y] zk[16 + y]`.
fn zk_high(x: &[E]) -> E {
    TWIST * dot_k(x, &ZK_HIGH)
}
/// The extension of zk at a point, from the point's eq table.
pub(super) fn zk_at(lanes: &[E]) -> E {
    dot_k(lanes, &ZK_LOW) + zk_high(&lanes[16..])
}

/// The values at z of the skip domain's subspace polynomials of orders 0 to 6.
pub(super) fn subspace_values(z: E) -> [E; 7] {
    let mut at = [z; 7];
    for k in 0..6 {
        at[k + 1] = (at[k].sq() + at[k]).mul_k(STEP[k])
    }
    at
}
/// `What_k(z) + 1 + What_k(h 2^(k+1))`, the factor of order k that is 1 at the named point.
fn side(at: &[E; 7], k: usize, h: usize) -> E {
    at[k] + E::from_k(1 ^ what(k, h))
}
/// Joins the pairs of values that differ in bit k of their point, among the points from 64 on.
fn skip_fold(g: &[E], at: &[E; 7], k: usize) -> Vec<E> {
    let half = g.len() / 2;
    let mut out = Vec::with_capacity(half);
    for h in 0..half {
        let (low, high) = (g[2 * h], g[2 * h + 1]);
        out.push(high + side(at, k, half + h) * (low + high))
    }
    out
}
/// The values g, followed by their sum.
fn with_sum(mut g: Vec<E>) -> Vec<E> {
    let mut sum = E::ZERO;
    for i in 0..g.len() {
        sum += g[i]
    }
    g.push(sum);
    g
}
/// The value G(z) of the polynomial of degree at most 126 that is zero at points 0 to 63.
///
/// At points 64 to 126 it takes the 63 values g.
pub(super) fn skip_value(g: Vec<E>, at: &[E; 7]) -> E {
    let mut g = with_sum(g);
    for k in 0..6 {
        g = skip_fold(&g, at, k)
    }
    g[0] * at[6]
}
/// Splits each weight in two by bit k of the point.
fn lagrange_split(lag: &[E], at: &[E; 7], k: usize) -> Vec<E> {
    let mut out = Vec::with_capacity(2 * lag.len());
    for h in 0..lag.len() {
        let low = lag[h] * side(at, k, h);
        out.push(low);
        out.push(low + lag[h])
    }
    out
}
/// The Lagrange weights `lag` of points 0 to 63 at z.
pub(super) fn lagrange(at: &[E; 7]) -> Vec<E> {
    let mut lag = Vec::new();
    lag.push(E::ONE);
    for j in 0..6 {
        lag = lagrange_split(&lag, at, 5 - j)
    }
    lag
}

/// The draws that RR, Kr and wrow read, with the eq tables of their points.
pub(super) struct Drawn {
    /// The Lagrange weights at the skip round's challenge.
    lag: Vec<E>,
    /// The coins `a_0` to `a_5` of the linear check.
    al: Vec<E>,
    /// The eq tables of rt, zt and zy.
    rt: Vec<E>,
    zt: Vec<E>,
    zy: Vec<E>,
    /// The lane weights wb1.
    wb1: Vec<E>,
}
/// wb1 by lane `k + 5 y`: `eq(zy, y) qa_k d_k`.
fn lane_weights(al: &[E], zy: &[E]) -> Vec<E> {
    let quadratic = [al[1] + al[3], al[2] + al[3], al[0] + al[2], al[1], al[0]];
    let mut wb1 = Vec::with_capacity(25);
    for i in 0..25 {
        wb1.push(zy[i / 5] * quadratic[i % 5].mul_k(DELTA[i % 5]))
    }
    wb1
}
/// The sum of the weights of each column of lanes.
fn columns(w: &[E]) -> [E; 5] {
    let mut sums = [E::ZERO; 5];
    for x in 0..5 {
        sums[x] = w[x] + w[x + 5] + w[x + 10] + w[x + 15] + w[x + 20]
    }
    sums
}
/// The sums S0 and S1 for the table `Cr_y` in r and the lane weights w, which are pulled back through one round.
fn by_side(wb1: &[E], r: &[E], w: &[E]) -> (E, E) {
    let (column, mut s0, mut s1) = (columns(w), Acc::default(), Acc::default());
    for i in 0..25 {
        let (turn, x, to) = (RHO[i], i % 5, lane_after_pi(i));
        let u = r[turn] * (w[i] + column[(x + 4) % 5]) + r[turn + 1] * column[(x + 1) % 5];
        s0.add_prod_k(u, WB0[to]);
        s1.add_prod(u, wb1[to])
    }
    (s0.reduce(), s1.reduce())
}
/// The sum over the steps `t = 24 u + j` with j from 1 on of `q[t] e[t - 1]`.
fn shifted(q: &[E], e: &[E]) -> E {
    let mut sum = E::ZERO;
    for u in 0..UNITS {
        let t = ROUNDS * u;
        sum += dot(&q[t + 1..t + ROUNDS], &e[t..t + ROUNDS - 1])
    }
    sum
}
/// The sum over the units u of `q[24 u + j]`.
fn over_units(q: &[E], j: usize) -> E {
    let mut sum = E::ZERO;
    for u in 0..UNITS {
        sum += q[ROUNDS * u + j]
    }
    sum
}
/// The sums over the units u of `eq(p, u) q[24 u]`, for the two tables q.
fn first_steps(p: &[E], q0: &[E], q1: &[E]) -> (E, E) {
    let (mut a, mut b) = (E::ZERO, E::ZERO);
    for u in 0..UNITS {
        let weight = eq_at(p, u);
        a += weight * q0[ROUNDS * u];
        b += weight * q1[ROUNDS * u]
    }
    (a, b)
}
impl Drawn {
    /// Takes the points rt and zt, and the eq table of zy.
    pub(super) fn new(lag: Vec<E>, al: Vec<E>, rt: &[E], zt: &[E], zy: Vec<E>) -> Self {
        let wb1 = lane_weights(&al, &zy);
        Self { lag, al, rt: eq_table(rt), zt: eq_table(zt), zy, wb1 }
    }
    /// RR at the column point (pj, ps).
    pub(super) fn rr(&self, column: &[E]) -> E {
        let steps = eq_table(&column[..LOG_ROW_SLOTS]);
        let lanes = eq_table(&column[LOG_ROW_SLOTS..LOG_WORDS]);
        let r = correlate(&column[LOG_WORDS..], &self.lag);
        let (s0, s1) = by_side(&self.wb1, &r, &lanes);
        let same = dot(&self.rt[..ROUNDS * UNITS], &steps[..ROUNDS * UNITS]);
        let outputs = dot_k(&lanes, &WO) * r[0] * same;
        self.al[4] * (s0 * shifted(&self.rt, &steps) + outputs) + s1 * shifted(&self.zt, &steps)
    }
    /// Kr, the part of the round constants.
    pub(super) fn kr(&self) -> E {
        let mut sum = E::ZERO;
        for j in 0..ROUNDS {
            sum += over_units(&self.rt, j) * subset(&self.lag, RC[j])
        }
        self.al[4] * sum.mul_k(WO[0])
    }
    /// The weight of a generic row at the row index, without its factor `Cr(0)`.
    fn generic(&self, index: &[E]) -> E {
        let (al, sel) = (&self.al, eq_table(&index[..3]));
        let (yb, slot) = (eq_table(&index[3..7]), eq_table(&index[7..]));
        let w0 = al[4] * (sel[2] + sel[5].mul_k(ALPHA));
        let w1 = al[0] * sel[0] + al[1] * sel[1] + al[2].mul_k(ALPHA) * sel[3] + al[3] * sel[4];
        let (y0, y1) = (zk_high(&yb), dot(&yb, &self.zy[16..]));
        w0 * y0 * dot(&slot, &self.rt[..64]) + w1 * y1 * dot(&slot, &self.zt[..64])
    }
    /// wrow at the row point (b', c, idx).
    pub(super) fn wrow(&self, row: &[E]) -> E {
        let (c, index) = (row[6], &row[7..]);
        let r = correlate(&row[..6], &self.lag);
        let (s0, s1) = by_side(&self.wb1, &r, &eq_table(&index[..5]));
        let (b0, b1) = first_steps(&index[5..], &self.rt, &self.zt);
        c.plus_one() * (r[0] * self.generic(index)) + c * (self.al[4] * s0 * b0 + s1 * b1)
    }
}
